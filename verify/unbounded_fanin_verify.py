"""
Exact Symbolic Verification & Adversarial
Stress-Test Companion for arXiv:2611.23622v1 (Unbounded Fan-In Lower Bounds).

Pure Python stdlib only: __future__, dataclasses, fractions, itertools, math, random, typing.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
import random
from typing import Any

Monomial = tuple[tuple[int, int], ...]
Poly = dict[Monomial, Fraction]


# ---------------------------------------------------------------------------
# 1. Exact Multivariate Polynomials (Fraction / GF(p))
# ---------------------------------------------------------------------------

def _norm(val: int | Fraction, mod_p: int | None = None) -> Fraction:
    f = val if isinstance(val, Fraction) else Fraction(val)
    return f if mod_p is None else Fraction((f.numerator * pow(f.denominator, -1, mod_p)) % mod_p, 1)


def poly_zero() -> Poly:
    return {}


def poly_const(val: int | Fraction, mod_p: int | None = None) -> Poly:
    c = _norm(val, mod_p)
    return {} if c == 0 else {(): c}


def poly_var(idx: int, mod_p: int | None = None) -> Poly:
    return {((idx, 1),): _norm(1, mod_p)}


def poly_norm(p: Poly, mod_p: int | None = None) -> Poly:
    return {m: nc for m, c in p.items() if (nc := _norm(c, mod_p)) != 0}


def poly_add(a: Poly, b: Poly, mod_p: int | None = None) -> Poly:
    out = dict(a) if mod_p is None else poly_norm(a, mod_p)
    for m, c in b.items():
        nc = _norm(out.get(m, Fraction(0)) + c, mod_p)
        if nc == 0:
            out.pop(m, None)
        else:
            out[m] = nc
    return out


def poly_scale(a: Poly, scalar: int | Fraction, mod_p: int | None = None) -> Poly:
    s = _norm(scalar, mod_p)
    if s == 0 or not a:
        return {}
    return {m: nc for m, c in a.items() if (nc := _norm(c * s, mod_p)) != 0}


def poly_sub(a: Poly, b: Poly, mod_p: int | None = None) -> Poly:
    return poly_add(a, poly_scale(b, -1, mod_p), mod_p)


def _mul_mon(m1: Monomial, m2: Monomial) -> Monomial:
    if not m1 or not m2:
        return m2 if not m1 else m1
    res: list[tuple[int, int]] = []
    i = j = 0
    while i < len(m1) and j < len(m2):
        v1, e1 = m1[i]; v2, e2 = m2[j]
        if v1 == v2:
            res.append((v1, e1 + e2)); i += 1; j += 1
        elif v1 < v2:
            res.append((v1, e1)); i += 1
        else:
            res.append((v2, e2)); j += 1
    return tuple(res) + m1[i:] + m2[j:]


def poly_mul(a: Poly, b: Poly, mod_p: int | None = None) -> Poly:
    if not a or not b:
        return {}
    if len(a) > len(b):
        a, b = b, a
    out: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = _mul_mon(m1, m2)
            nc = _norm(out.get(m, Fraction(0)) + c1 * c2, mod_p)
            if nc == 0:
                out.pop(m, None)
            else:
                out[m] = nc
    return out


def poly_degree(p: Poly) -> int:
    return max((sum(e for _, e in m) for m in p), default=0)


def poly_vars(p: Poly) -> set[int]:
    return {v for m in p for v, _ in m}


def poly_eval(p: Poly, pt: dict[int, Fraction] | list[Fraction] | tuple[Fraction, ...], mod_p: int | None = None) -> Fraction:
    acc, is_seq = Fraction(0), isinstance(pt, (list, tuple))
    for m, c in p.items():
        term = c
        for v, e in m:
            val = pt[v] if is_seq else pt.get(v, Fraction(0))
            if val == 0:
                term = Fraction(0); break
            term *= val ** e
        acc += term
    return _norm(acc, mod_p)


def poly_substitute(p: Poly, repl: dict[int, Poly], mod_p: int | None = None) -> Poly:
    out: Poly = {}
    for m, c in p.items():
        term = poly_const(c, mod_p)
        for v, e in m:
            sub = repl.get(v, poly_var(v, mod_p))
            for _ in range(e):
                term = poly_mul(term, sub, mod_p)
        out = poly_add(out, term, mod_p)
    return out


# ---------------------------------------------------------------------------
# 2. Def A.1 Unbounded Fan-In Arithmetic Circuit DAG & Exact Verifier
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Gate:
    kind: str  # "var", "const", "sum", "prod"
    var_idx: int | None = None
    const: Fraction = Fraction(0)
    terms: tuple[tuple[int, Fraction], ...] = ()
    factors: tuple[int, ...] = ()


class ArithCircuit:
    """Exact Definition A.1 unbounded fan-in arithmetic circuit DAG."""

    def __init__(self, n_vars: int, var_names: tuple[str, ...] | list[str] | None = None, mod_p: int | None = None) -> None:
        self.n_vars = n_vars
        self.var_names = tuple(var_names) if var_names is not None else tuple(f"x{i}" for i in range(n_vars))
        self.mod_p = mod_p
        self.gates: list[Gate] = []
        self.outputs: tuple[int, ...] = ()
        self._var_cache: dict[int, int] = {}
        self._const_cache: dict[Fraction, int] = {}

    def var(self, idx: int) -> int:
        if not (0 <= idx < self.n_vars):
            raise IndexError(f"Variable index {idx} out of range")
        if idx not in self._var_cache:
            self._var_cache[idx] = len(self.gates)
            self.gates.append(Gate(kind="var", var_idx=idx))
        return self._var_cache[idx]

    def const(self, val: int | Fraction) -> int:
        c = _norm(val, self.mod_p)
        if c not in self._const_cache:
            self._const_cache[c] = len(self.gates)
            self.gates.append(Gate(kind="const", const=c))
        return self._const_cache[c]

    def sum(self, terms: list[tuple[int, int | Fraction]] | tuple[tuple[int, int | Fraction], ...]) -> int:
        merged: dict[int, Fraction] = {}
        for gid, coeff in terms:
            if not (0 <= gid < len(self.gates)):
                raise IndexError(f"Invalid gate id {gid}")
            nc = _norm(merged.get(gid, Fraction(0)) + coeff, self.mod_p)
            if nc == 0:
                merged.pop(gid, None)
            else:
                merged[gid] = nc
        if not merged:
            return self.const(0)
        gid = len(self.gates)
        self.gates.append(Gate(kind="sum", terms=tuple(sorted(merged.items()))))
        return gid

    def affine(self, terms: list[tuple[int, int | Fraction]] | tuple[tuple[int, int | Fraction], ...], offset: int | Fraction = 0) -> int:
        all_t = list(terms)
        if (off := _norm(offset, self.mod_p)) != 0:
            all_t.append((self.const(1), off))
        return self.sum(all_t)

    def prod(self, factors: list[int] | tuple[int, ...]) -> int:
        if len(factors) < 2:
            raise ValueError(f"Def A.1 requires product fan-in >= 2, got {len(factors)}")
        if any(not (0 <= gid < len(self.gates)) for gid in factors):
            raise IndexError("Invalid factor gate id")
        gid = len(self.gates)
        self.gates.append(Gate(kind="prod", factors=tuple(factors)))
        return gid

    def set_outputs(self, outputs: list[int] | tuple[int, ...]) -> None:
        if any(not (0 <= gid < len(self.gates)) for gid in outputs):
            raise IndexError("Invalid output gate id")
        self.outputs = tuple(outputs)

    @property
    def product_count(self) -> int:
        return sum(1 for g in self.gates if g.kind == "prod")

    @property
    def fanins(self) -> list[int]:
        return [len(g.factors) for g in self.gates if g.kind == "prod"]

    @property
    def max_fanin(self) -> int:
        return max(self.fanins, default=0)

    def validate(self) -> None:
        for idx, g in enumerate(self.gates):
            if g.kind == "var" and (g.var_idx is None or not (0 <= g.var_idx < self.n_vars)):
                raise ValueError(f"Invalid var gate {idx}")
            elif g.kind == "sum" and any(not (0 <= cid < idx) for cid, _ in g.terms):
                raise ValueError(f"Non-topological sum edge at {idx}")
            elif g.kind == "prod" and (len(g.factors) < 2 or any(not (0 <= cid < idx) for cid in g.factors)):
                raise ValueError(f"Invalid prod gate {idx}")
            elif g.kind not in ("var", "const", "sum", "prod"):
                raise ValueError(f"Unknown gate kind {g.kind!r}")
        if any(not (0 <= oid < len(self.gates)) for oid in self.outputs):
            raise ValueError("Invalid output id")

    def evaluate_gate_polys(self) -> list[Poly]:
        self.validate()
        vals: list[Poly] = []
        mp = self.mod_p
        for g in self.gates:
            if g.kind == "var":
                assert g.var_idx is not None
                vals.append(poly_var(g.var_idx, mp))
            elif g.kind == "const":
                vals.append(poly_const(g.const, mp))
            elif g.kind == "sum":
                acc: Poly = {}
                for cid, coeff in g.terms:
                    acc = poly_add(acc, poly_scale(vals[cid], coeff, mp), mp)
                vals.append(acc)
            else:
                acc = vals[g.factors[0]]
                for cid in g.factors[1:]:
                    acc = poly_mul(acc, vals[cid], mp)
                vals.append(acc)
        return vals

    def evaluate_polys(self) -> list[Poly]:
        vals = self.evaluate_gate_polys()
        return [vals[oid] for oid in self.outputs]

    def evaluate_point(self, point: list[Fraction] | tuple[Fraction, ...]) -> list[Fraction]:
        self.validate()
        mp, pt = self.mod_p, [_norm(x, self.mod_p) for x in point]
        vals: list[Fraction] = []
        for g in self.gates:
            if g.kind == "var":
                assert g.var_idx is not None
                vals.append(pt[g.var_idx])
            elif g.kind == "const":
                vals.append(g.const)
            elif g.kind == "sum":
                vals.append(_norm(sum((coeff * vals[cid] for cid, coeff in g.terms), Fraction(0)), mp))
            else:
                vals.append(_norm(math.prod(vals[cid] for cid in g.factors), mp))
        return [vals[oid] for oid in self.outputs]


def verify_circuit_exact(
    circuit: ArithCircuit,
    target_polys: list[Poly] | tuple[Poly, ...],
    mod_p: int | None = None,
    num_random_checks: int = 8,
    seed: int = 0,
    bounded_eval: bool = False,
) -> dict[str, Any]:
    """Verify circuit symbolically and numerically against target polynomials."""
    mp = mod_p if mod_p is not None else circuit.mod_p
    computed = circuit.evaluate_polys()
    if len(computed) != len(target_polys):
        raise ValueError(f"Output count mismatch: {len(computed)} vs {len(target_polys)}")

    symbolic_mismatches, max_coeff_err = 0, Fraction(0)
    for got, tgt in zip(computed, target_polys):
        if diff := poly_sub(got, poly_norm(tgt, mp), mp):
            symbolic_mismatches += 1
            max_coeff_err = max(max_coeff_err, *(abs(c) for c in diff.values()))

    rng, max_eval_err = random.Random(seed), Fraction(0)
    for _ in range(num_random_checks):
        if mp is not None:
            pt = [Fraction(rng.randrange(mp)) for _ in range(circuit.n_vars)]
        elif bounded_eval:
            pt = [Fraction(rng.randint(-4, 4), 4) for _ in range(circuit.n_vars)]
        else:
            pt = [Fraction(rng.randint(-3, 3), rng.choice((1, 2))) for _ in range(circuit.n_vars)]
        for gv, tv in zip(circuit.evaluate_point(pt), [poly_eval(t, pt, mp) for t in target_polys]):
            max_eval_err = max(max_eval_err, abs(_norm(gv - tv, mp)))

    return {
        "exact": symbolic_mismatches == 0 and max_eval_err == 0,
        "symbolic_mismatches": symbolic_mismatches,
        "max_abs_error": max_coeff_err,
        "max_eval_error": max_eval_err,
        "product_count": circuit.product_count,
        "max_fanin": circuit.max_fanin,
        "num_outputs": len(target_polys),
    }


# ---------------------------------------------------------------------------
# 3. Optimal r + 3c Circuits: R^r x C^c (Q), F_4^c (GF(2)), F_9^c (GF(3))
# ---------------------------------------------------------------------------

def build_real_complex_target(r: int, c: int) -> tuple[list[Poly], tuple[str, ...]]:
    names: list[str] = []
    targets: list[Poly] = []
    for t in range(r):
        i0 = len(names)
        names.extend((f"xr{t}", f"yr{t}"))
        targets.append(poly_mul(poly_var(i0), poly_var(i0 + 1)))
    for k in range(c):
        b = len(names)
        names.extend((f"ac{k}", f"bc{k}", f"apc{k}", f"bpc{k}"))
        a, bv, ap, bp = (poly_var(b + j) for j in range(4))
        targets.extend((poly_sub(poly_mul(a, ap), poly_mul(bv, bp)), poly_add(poly_mul(a, bp), poly_mul(bv, ap))))
    return targets, tuple(names)


def build_real_complex_optimal_circuit(r: int, c: int) -> ArithCircuit:
    _, names = build_real_complex_target(r, c)
    circ = ArithCircuit(len(names), names)
    outs = [circ.prod((circ.var(2 * t), circ.var(2 * t + 1))) for t in range(r)]
    base = 2 * r
    for k in range(c):
        a, b, ap, bp = (circ.var(base + 4 * k + j) for j in range(4))
        p1, p2 = circ.prod((a, ap)), circ.prod((b, bp))
        p3 = circ.prod((circ.sum(((a, 1), (b, 1))), circ.sum(((ap, 1), (bp, 1)))))
        outs.extend((circ.sum(((p1, 1), (p2, -1))), circ.sum(((p3, 1), (p1, -1), (p2, -1)))))
    circ.set_outputs(outs)
    return circ


def build_gf_quad_ext_circuit_and_target(c: int, mod_p: int) -> tuple[ArithCircuit, list[Poly]]:
    """Build 3c-product Karatsuba circuit for F_4^c (mod 2, tau^2+tau+1=0) or F_9^c (mod 3, tau^2+1=0)."""
    if mod_p not in (2, 3):
        raise ValueError(f"Expected prime 2 or 3, got {mod_p}")
    names = tuple(f"{lbl}{k}" for k in range(c) for lbl in ("a0_", "a1_", "b0_", "b1_"))
    circ = ArithCircuit(4 * c, names, mod_p=mod_p)
    targets: list[Poly] = []
    outs: list[int] = []
    for k in range(c):
        b = 4 * k
        a0p, a1p, b0p, b1p = (poly_var(b + j, mod_p) for j in range(4))
        a0, a1, b0, b1 = (circ.var(b + j) for j in range(4))
        p1, p2 = circ.prod((a0, b0)), circ.prod((a1, b1))
        p3 = circ.prod((circ.sum(((a0, 1), (a1, 1))), circ.sum(((b0, 1), (b1, 1)))))
        if mod_p == 2:
            targets.append(poly_add(poly_mul(a0p, b0p, 2), poly_mul(a1p, b1p, 2), 2))
            targets.append(poly_add(poly_add(poly_mul(a0p, b1p, 2), poly_mul(a1p, b0p, 2), 2), poly_mul(a1p, b1p, 2), 2))
            outs.extend((circ.sum(((p1, 1), (p2, 1))), circ.sum(((p3, 1), (p1, 1)))))
        else:
            targets.append(poly_sub(poly_mul(a0p, b0p, 3), poly_mul(a1p, b1p, 3), 3))
            targets.append(poly_add(poly_mul(a0p, b1p, 3), poly_mul(a1p, b0p, 3), 3))
            outs.extend((circ.sum(((p1, 1), (p2, 2))), circ.sum(((p3, 1), (p1, 2), (p2, 2)))))
    circ.set_outputs(outs)
    return circ, targets


def verify_optimal_r_plus_3c_suite() -> dict[str, Any]:
    rc_res, f4_res, f9_res = {}, {}, {}
    for r, c in ((0, 1), (0, 2), (0, 3), (0, 4), (2, 3)):
        tgts, _ = build_real_complex_target(r, c)
        res = verify_circuit_exact(build_real_complex_optimal_circuit(r, c), tgts, seed=r * 10 + c)
        res["expected_products"] = r + 3 * c
        res["passed"] = res["exact"] and res["max_abs_error"] == 0 and res["product_count"] == r + 3 * c
        rc_res[f"R^{r}xC^{c}"] = res
    for c in (1, 2, 3):
        for mod_p, bucket, tag in ((2, f4_res, "F4"), (3, f9_res, "F9")):
            circ, tgts = build_gf_quad_ext_circuit_and_target(c, mod_p)
            res = verify_circuit_exact(circ, tgts, mod_p=mod_p, seed=mod_p * 10 + c)
            res["passed"] = res["exact"] and res["max_abs_error"] == 0 and res["product_count"] == 3 * c
            bucket[f"{tag}^{c}"] = res
    return {"real_complex": rc_res, "F4_over_F2": f4_res, "F9_over_F3": f9_res, "passed": all(v["passed"] for d in (rc_res, f4_res, f9_res) for v in d.values())}


# ---------------------------------------------------------------------------
# 4. Exact vs Approximate Separation: M_2|_{a22=0} (6 vs Bini 5) & Spiizer E.24
# ---------------------------------------------------------------------------

M2_A22_ZERO_NAMES = ("a11", "a12", "a21", "b11", "b12", "b21", "b22")


def m2_a22_zero_targets(mod_p: int | None = None) -> tuple[list[Poly], tuple[str, ...]]:
    a11, a12, a21, b11, b12, b21, b22 = (poly_var(i, mod_p) for i in range(7))
    return [poly_add(poly_mul(a11, b11, mod_p), poly_mul(a12, b21, mod_p), mod_p), poly_add(poly_mul(a11, b12, mod_p), poly_mul(a12, b22, mod_p), mod_p), poly_mul(a21, b11, mod_p), poly_mul(a21, b12, mod_p)], M2_A22_ZERO_NAMES


def build_m2_a22_zero_exact_circuit(mod_p: int | None = None) -> ArithCircuit:
    circ = ArithCircuit(7, M2_A22_ZERO_NAMES, mod_p=mod_p)
    a11, a12, a21, b11, b12, b21, b22 = (circ.var(i) for i in range(7))
    p1, p2, p3, p4 = circ.prod((a11, b11)), circ.prod((a12, b21)), circ.prod((a11, b12)), circ.prod((a12, b22))
    circ.set_outputs((circ.sum(((p1, 1), (p2, 1))), circ.sum(((p3, 1), (p4, 1))), circ.prod((a21, b11)), circ.prod((a21, b12))))
    return circ


def build_bini_5prod_circuit(delta: Fraction) -> ArithCircuit:
    if delta == 0:
        raise ValueError("Bini border-rank circuit has delta^-1 pole at delta=0")
    circ = ArithCircuit(7, M2_A22_ZERO_NAMES)
    a11, a12, a21, b11, b12, b21, b22 = (circ.var(i) for i in range(7))
    p1 = circ.prod((circ.sum(((a12, 1), (a11, delta))), circ.sum(((b12, 1), (b22, delta)))))
    p2 = circ.prod((circ.sum(((a21, 1), (a11, delta))), b11))
    p3 = circ.prod((a12, b12))
    p4 = circ.prod((a21, circ.sum(((b11, 1), (b12, 1), (b21, delta)))))
    p5 = circ.prod((circ.sum(((a12, 1), (a21, 1))), circ.sum(((b12, 1), (b21, delta)))))
    inv = Fraction(1) / delta
    circ.set_outputs((circ.sum(((p2, inv), (p3, -inv), (p4, -inv), (p5, inv))), circ.sum(((p1, inv), (p3, -inv))), p2, circ.sum(((p5, 1), (p3, -1)))))
    return circ


def build_spiizer_e24_approx_circuit(c: int, delta: Fraction) -> ArithCircuit:
    """Spiizer Example E.24: 2c+1 unbounded fan-in product gates for C^c with O(delta^2) error."""
    if delta == 0:
        raise ValueError("E.24 circuit requires delta != 0 (delta^-2 output scaling)")
    _, names = build_real_complex_target(0, c)
    circ = ArithCircuit(4 * c, names)
    one, vs = circ.const(1), [circ.var(i) for i in range(4 * c)]
    g_delta = lambda forms: circ.prod([g for u in forms for g in (circ.sum(((one, 1), (u, delta))), circ.sum(((one, 1), (u, -delta))))])
    g0, scale = g_delta(vs), Fraction(1) / (2 * delta * delta)
    outs: list[int] = []
    for k in range(c):
        other = [vs[j] for j in range(4 * c) if not (4 * k <= j < 4 * (k + 1))]
        ak, bk, apk, bpk = vs[4 * k : 4 * k + 4]
        g_kr = g_delta(other + [circ.sum(((ak, 1), (apk, -1))), circ.sum(((bk, 1), (bpk, 1)))])
        g_ki = g_delta(other + [circ.sum(((ak, 1), (bpk, -1))), circ.sum(((bk, 1), (apk, -1)))])
        outs.extend((circ.sum(((g_kr, scale), (g0, -scale))), circ.sum(((g_ki, scale), (g0, -scale)))))
    circ.set_outputs(outs)
    return circ


def verify_exact_vs_approx_separation() -> dict[str, Any]:
    m2_tgts, _ = m2_a22_zero_targets()
    m2_exact = verify_circuit_exact(build_m2_a22_zero_exact_circuit(), m2_tgts, seed=42)
    deltas = (Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000))
    bini_runs, e24_runs, (c3_tgts, _) = [], [], build_real_complex_target(0, 3)

    for d in deltas:
        res_b = verify_circuit_exact(build_bini_5prod_circuit(d), m2_tgts, num_random_checks=12, seed=7, bounded_eval=True)
        res_b.update({"delta": str(d), "inv_delta_blowup": str(Fraction(1) / d), "exact_linear_coeff_ratio": str(res_b["max_abs_error"] / d)})
        bini_runs.append(res_b)
        ec = build_spiizer_e24_approx_circuit(3, d)
        res_e = verify_circuit_exact(ec, c3_tgts, num_random_checks=12, seed=9, bounded_eval=True)
        res_e.update({"delta": str(d), "fanins": ec.fanins, "output_scale_delta_inv2": str(Fraction(1) / (2 * d * d)), "coeff_err_over_delta2": str(res_e["max_abs_error"] / (d * d)), "eval_err_over_delta2": str(res_e["max_eval_error"] / (d * d))})
        e24_runs.append(res_e)

    bini_ok = all(r["product_count"] == 5 and r["max_abs_error"] == Fraction(r["delta"]) and r["exact_linear_coeff_ratio"] == "1" for r in bini_runs)
    e24_ok = (
        all(r["product_count"] == 7 and r["fanins"] == [24, 20, 20, 20, 20, 20, 20] and Fraction(r["coeff_err_over_delta2"]) == 2 for r in e24_runs)
        and Fraction(e24_runs[1]["eval_err_over_delta2"]) > 0
        and abs(Fraction(e24_runs[2]["eval_err_over_delta2"]) - Fraction(e24_runs[1]["eval_err_over_delta2"])) < Fraction(1, 5) * Fraction(e24_runs[1]["eval_err_over_delta2"])
    )
    return {"m2_a22_zero_exact": m2_exact, "bini_5prod": bini_runs, "spiizer_e24_c3": e24_runs, "exact_rank_barrier": "C_2(M_2|_{a22=0}) = C_inf(M_2|_{a22=0}) = 6 > border_rank = 5 (delta^-1 pole)", "passed": m2_exact["exact"] and m2_exact["product_count"] == 6 and bini_ok and e24_ok}


# ---------------------------------------------------------------------------
# 5. Topological Division-Algebra Elimination & Adversarial Nested Stress-Test
# ---------------------------------------------------------------------------

def _rref_rank(matrix: list[list[Fraction]], mod_p: int | None = None) -> int:
    m = [[_norm(x, mod_p) for x in row] for row in matrix]
    rows, cols, r = len(m), (len(m[0]) if m else 0), 0
    for c in range(cols):
        if (piv := next((i for i in range(r, rows) if m[i][c] != 0), None)) is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = _norm(1, mod_p) / m[r][c] if mod_p is None else Fraction(pow(int(m[r][c]), -1, mod_p))
        for j in range(c, cols):
            m[r][j] = _norm(m[r][j] * inv, mod_p)
        for i in range(rows):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                for j in range(c, cols):
                    m[i][j] = _norm(m[i][j] - fac * m[r][j], mod_p)
        r += 1
    return r


def simplify_circuit(circuit: ArithCircuit, subst: dict[int, int | Fraction] | None = None) -> tuple[ArithCircuit, list[Poly]]:
    """Optionally specialize variables and collapse removable product gates (0 or <=1 non-const factor)."""
    mp = circuit.mod_p
    if subst:
        tmp = ArithCircuit(circuit.n_vars, circuit.var_names, mp)
        gm = []
        for g in circuit.gates:
            if g.kind == "var":
                assert g.var_idx is not None
                gm.append(tmp.const(subst[g.var_idx]) if g.var_idx in subst else tmp.var(g.var_idx))
            elif g.kind == "const":
                gm.append(tmp.const(g.const))
            elif g.kind == "sum":
                gm.append(tmp.sum([(gm[c], w) for c, w in g.terms]))
            else:
                gm.append(tmp.prod([gm[c] for c in g.factors]))
        tmp.set_outputs([gm[o] for o in circuit.outputs])
        circuit = tmp

    polys = circuit.evaluate_gate_polys()
    nc = ArithCircuit(circuit.n_vars, circuit.var_names, mp)
    gmap: list[int] = []
    for idx, g in enumerate(circuit.gates):
        p = polys[idx]
        if not p or (len(p) == 1 and () in p):
            gmap.append(nc.const(p.get((), Fraction(0))))
        elif g.kind == "var":
            assert g.var_idx is not None
            gmap.append(nc.var(g.var_idx))
        elif g.kind == "const":
            gmap.append(nc.const(g.const))
        elif g.kind == "sum":
            gmap.append(nc.sum([(gmap[c], w) for c, w in g.terms]))
        else:
            scale, active_f = Fraction(1), []
            for fid in g.factors:
                fp = polys[fid]
                if len(fp) == 1 and () in fp:
                    scale = _norm(scale * fp[()], mp)
                else:
                    active_f.append(gmap[fid])
            if scale == 0 or not active_f:
                gmap.append(nc.const(scale if not active_f else 0))
            elif len(active_f) == 1:
                gmap.append(nc.sum(((active_f[0], scale),)))
            else:
                pg = nc.prod(active_f)
                gmap.append(pg if scale == 1 else nc.sum(((pg, scale),)))
    nc.set_outputs([gmap[o] for o in circuit.outputs])
    return nc, nc.evaluate_gate_polys()


def _extract_x1_linear_part(p: Poly, x1_set: set[int]) -> tuple[dict[int, Fraction], bool]:
    lin: dict[int, Fraction] = {}
    for m, c in p.items():
        x1_deg = sum(e for v, e in m if v in x1_set)
        if x1_deg == 0:
            continue
        if x1_deg > 1 or len(m) != 1:
            return {}, False
        lin[m[0][0]] = c
    return lin, True


def eliminate_one_step(circuit: ArithCircuit, x1_vars: set[int] | tuple[int, ...], x2_vars: set[int] | tuple[int, ...]) -> dict[str, Any]:
    """Execute one constructive topological elimination step on first active prod gate outside R=F[X_2]."""
    x1_set, x2_set = set(x1_vars), set(x2_vars)
    circ, polys = simplify_circuit(circuit)
    mp, active_before = circ.mod_p, circ.product_count
    i_min = next((idx for idx, g in enumerate(circ.gates) if g.kind == "prod" and not poly_vars(polys[idx]).issubset(x2_set)), None)
    if i_min is None:
        return {"eliminated": False, "reason": "no_active_prod_outside_R", "circuit": circ, "active_before": active_before, "active_after": active_before, "earlier_gates_in_R": True}

    earlier_in_r = all(not (circ.gates[k].kind == "prod" and not poly_vars(polys[k]).issubset(x2_set)) for k in range(i_min))
    earlier_affine = all(_extract_x1_linear_part(polys[k], x1_set)[1] for k in range(i_min))
    if not (earlier_in_r and earlier_affine):
        raise AssertionError(f"Topological invariant failed before gate {i_min}")

    chosen_factor, chosen_lin = None, {}
    for fid in circ.gates[i_min].factors:
        lin, is_lin = _extract_x1_linear_part(polys[fid], x1_set)
        if not is_lin:
            raise AssertionError(f"Non-affine X1 factor at gate {i_min} factor {fid}")
        if lin:
            chosen_factor, chosen_lin = fid, lin; break

    assert chosen_factor is not None
    pivot_var = min(chosen_lin)
    c_p, inv_neg = chosen_lin[pivot_var], _norm(-Fraction(1) / chosen_lin[pivot_var], mp)

    nc, r_map = ArithCircuit(circ.n_vars, circ.var_names, mp), {}
    for idx in range(i_min):
        g = circ.gates[idx]
        if g.kind == "var":
            assert g.var_idx is not None
            r_map[idx] = nc.const(0) if g.var_idx in x1_set else nc.var(g.var_idx)
        elif g.kind == "const":
            r_map[idx] = nc.const(g.const)
        elif g.kind == "sum":
            r_map[idx] = nc.sum([(r_map[c], w) for c, w in g.terms])
        else:
            r_map[idx] = nc.const(0) if not polys[idx] else nc.prod([r_map[c] for c in g.factors])

    pivot_wire = nc.sum([(r_map[chosen_factor], inv_neg)] + [(nc.var(v), _norm(-coeff / c_p, mp)) for v, coeff in sorted(chosen_lin.items()) if v != pivot_var])
    r_poly = {m: c for m, c in polys[chosen_factor].items() if all(v not in x1_set for v, _ in m)}
    sub_poly = poly_scale(r_poly, inv_neg, mp)
    for v, coeff in chosen_lin.items():
        if v != pivot_var:
            sub_poly = poly_add(sub_poly, poly_scale(poly_var(v, mp), _norm(-coeff / c_p, mp), mp), mp)

    next_map: list[int] = []
    for idx, g in enumerate(circ.gates):
        if g.kind == "var":
            assert g.var_idx is not None
            next_map.append(pivot_wire if g.var_idx == pivot_var else nc.var(g.var_idx))
        elif g.kind == "const":
            next_map.append(nc.const(g.const))
        elif g.kind == "sum":
            next_map.append(nc.sum([(next_map[c], w) for c, w in g.terms]))
        elif idx < i_min:
            next_map.append(r_map[idx])
        elif idx == i_min:
            next_map.append(nc.const(0))
        else:
            next_map.append(nc.prod([next_map[c] for c in g.factors]))
    nc.set_outputs([next_map[o] for o in circ.outputs])
    clean_nc, _ = simplify_circuit(nc)
    return {"eliminated": True, "i_min": i_min, "pivot_var": pivot_var, "sub_poly": sub_poly, "earlier_gates_in_R": earlier_in_r, "active_before": active_before, "active_after": clean_nc.product_count, "circuit": clean_nc}


def _bilinear_11_matrices(circuit: ArithCircuit, alpha: list[Fraction], x1_vars: tuple[int, ...], y_vars: tuple[int, ...], killed_ids: list[int]) -> dict[str, Any]:
    """Shift x1 -> alpha + x_tilde, set z -> 0, and inspect (1,1)-bilinear matrices."""
    mp, d = circuit.mod_p, len(x1_vars)
    x1_pos, y_pos = {v: i for i, v in enumerate(x1_vars)}, {v: j for j, v in enumerate(y_vars)}
    zmat = lambda: [[Fraction(0)] * d for _ in range(d)]
    add_mat = lambda a, b, sc: [[_norm(a[r][c] + sc * b[r][c], mp) for c in range(d)] for r in range(d)]

    def add_lin(dst: dict[int, Fraction], src: dict[int, Fraction], sc: Fraction) -> None:
        for k, val in src.items():
            if (nv := _norm(dst.get(k, Fraction(0)) + sc * val, mp)) != 0:
                dst[k] = nv
            else:
                dst.pop(k, None)

    c0, lx, ly, m11 = [], [], [], []
    for g in circuit.gates:
        if g.kind == "var":
            assert g.var_idx is not None
            vi = g.var_idx
            c0.append(_norm(alpha[x1_pos[vi]], mp) if vi in x1_pos else Fraction(0))
            lx.append({vi: _norm(1, mp)} if vi in x1_pos else {}); ly.append({vi: _norm(1, mp)} if vi in y_pos else {}); m11.append(zmat())
        elif g.kind == "const":
            c0.append(g.const); lx.append({}); ly.append({}); m11.append(zmat())
        elif g.kind == "sum":
            vc, vlx, vly, vm = Fraction(0), {}, {}, zmat()
            for cid, w in g.terms:
                vc = _norm(vc + w * c0[cid], mp); add_lin(vlx, lx[cid], w); add_lin(vly, ly[cid], w); vm = add_mat(vm, m11[cid], w)
            c0.append(vc); lx.append(vlx); ly.append(vly); m11.append(vm)
        else:
            fs, vlx, vly, vm, s = g.factors, {}, {}, zmat(), len(g.factors)
            for ia in range(s):
                if (oc := _norm(math.prod(c0[fs[im]] for im in range(s) if im != ia), mp)) != 0:
                    add_lin(vlx, lx[fs[ia]], oc); add_lin(vly, ly[fs[ia]], oc); vm = add_mat(vm, m11[fs[ia]], oc)
                for ib in range(s):
                    if ib != ia and (oc2 := _norm(math.prod(c0[fs[im]] for im in range(s) if im not in (ia, ib)), mp)) != 0:
                        for vx, cx in lx[fs[ia]].items():
                            for vy, cy in ly[fs[ib]].items():
                                vm[x1_pos[vx]][y_pos[vy]] = _norm(vm[x1_pos[vx]][y_pos[vy]] + oc2 * cx * cy, mp)
            c0.append(_norm(math.prod(c0[fid] for fid in fs), mp)); lx.append(vlx); ly.append(vly); m11.append(vm)

    kill_vecs, innov_ranks = [], []
    for kid in killed_ids:
        g, km, zero_fid, other_c = circuit.gates[kid], m11[kid], None, Fraction(1)
        for idx_f, fid in enumerate(g.factors):
            if zero_fid is None and c0[fid] == 0 and not ly[fid]:
                zero_fid = idx_f
            else:
                other_c = _norm(other_c * c0[fid], mp)
        innov = add_mat(km, m11[g.factors[zero_fid]], -other_c) if zero_fid is not None else km
        innov_ranks.append(_rref_rank(innov, mp))
        kill_vecs.append([innov[r][c] for r in range(d) for c in range(d)])

    base_rank = _rref_rank(kill_vecs, mp)
    surviving_outside = sum(1 for idx, g in enumerate(circuit.gates) if g.kind == "prod" and idx not in set(killed_ids) and _rref_rank(kill_vecs + [[m11[idx][r][c] for r in range(d) for c in range(d)]], mp) > base_rank)
    return {"innovation_ranks": innov_ranks, "all_innovations_rank_le_1": all(rk <= 1 for rk in innov_ranks), "surviving_outside_span": surviving_outside, "kill_span_dim": base_rank}


def run_topological_elimination(circuit: ArithCircuit, x1_vars: tuple[int, ...], y_vars: tuple[int, ...], z_vars: tuple[int, ...], target_d_polys: list[Poly] | tuple[Poly, ...], target_psi_polys: list[Poly] | tuple[Poly, ...] = (), mode: str = "division_algebra") -> dict[str, Any]:
    """Run d topological elimination steps on ArithCircuit computing D + psi or M_2|_{a22=0}."""
    mp, orig_count, d = circuit.mod_p, circuit.product_count, len(x1_vars)
    x2_vars = tuple(sorted(set(y_vars) | set(z_vars)))
    rem_x1, curr, steps, sub_map = set(x1_vars), circuit, [], {v: poly_var(v, mp) for v in x1_vars}

    for step_idx in range(d):
        res = eliminate_one_step(curr, rem_x1, x2_vars)
        if not res["eliminated"]:
            return {"status": "stalled_early", "step": step_idx, "steps": steps, "contradiction": True}
        assert res["earlier_gates_in_R"] and res["active_after"] < res["active_before"]
        piv = res["pivot_var"]; rem_x1.remove(piv)
        sub_map = {k: poly_substitute(v, {piv: res["sub_poly"]}, mp) for k, v in sub_map.items()}
        curr = res["circuit"]
        steps.append({"step": step_idx + 1, "pivot_var": piv, "i_min": res["i_min"], "active_before": res["active_before"], "active_after": res["active_after"]})

    alpha = [poly_eval(sub_map[v], {}, mp) for v in x1_vars]
    is_const_shift = all(poly_degree(sub_map[v]) == 0 and not poly_vars(sub_map[v]) for v in x1_vars)

    if mode == "m2_a22_zero":
        psi_circ, _ = simplify_circuit(curr, {1: 0})
        psi_ver = verify_circuit_exact(psi_circ, target_psi_polys, mod_p=mp)
        dropped = orig_count - curr.product_count
        return {"mode": mode, "outcome": "reduced_to_psi", "steps": steps, "dropped": dropped, "psi_products": psi_circ.product_count, "psi_verify": psi_ver, "passed": dropped >= 2 and psi_ver["exact"] and psi_ver["max_abs_error"] == 0 and psi_circ.product_count >= 4}

    y_step = eliminate_one_step(curr, set(y_vars), set(z_vars))
    psi_raw, _ = simplify_circuit(y_step["circuit"] if y_step["eliminated"] else curr, {y: 0 for y in y_vars})
    psi_circ = ArithCircuit(psi_raw.n_vars, psi_raw.var_names, mp)
    psi_circ.gates, psi_circ.outputs = list(psi_raw.gates), psi_raw.outputs[len(target_d_polys):]
    psi_circ, _ = simplify_circuit(psi_circ)
    dropped_total = orig_count - psi_circ.product_count

    if dropped_total >= d + 1:
        psi_ver = verify_circuit_exact(psi_circ, target_psi_polys, mod_p=mp) if target_psi_polys else {"exact": True, "max_abs_error": Fraction(0), "product_count": psi_circ.product_count, "num_outputs": 0}
        return {"mode": mode, "outcome": "dropped_d_plus_1", "steps": steps, "dropped": dropped_total, "alpha_shift": alpha, "psi_verify": psi_ver, "passed": psi_ver["exact"] and psi_ver["max_abs_error"] == 0 and psi_circ.product_count <= orig_count - (d + 1)}

    orig_clean, orig_polys = simplify_circuit(circuit)
    x2_set, alpha_repl = set(x2_vars), {v: poly_const(alpha[i], mp) for i, v in enumerate(x1_vars)}
    killed_ids = [gid for gid, g in enumerate(orig_clean.gates) if g.kind == "prod" and not poly_vars(orig_polys[gid]).issubset(x2_set) and poly_substitute(orig_polys[gid], alpha_repl, mp) == {}][:d]
    b11 = _bilinear_11_matrices(orig_clean, alpha, x1_vars, y_vars, killed_ids)
    x1_pos, y_pos, tgt_vecs = {v: i for i, v in enumerate(x1_vars)}, {v: j for j, v in enumerate(y_vars)}, []
    for tp in target_d_polys:
        mat = [[Fraction(0)] * d for _ in range(d)]
        for m, c in tp.items():
            if len(m) == 2 and m[0][1] == 1 and m[1][1] == 1:
                v0, v1 = m[0][0], m[1][0]
                if v0 in x1_pos and v1 in y_pos:
                    mat[x1_pos[v0]][y_pos[v1]] = _norm(c, mp)
                elif v1 in x1_pos and v0 in y_pos:
                    mat[x1_pos[v1]][y_pos[v0]] = _norm(c, mp)
        tgt_vecs.append([mat[r][c] for r in range(d) for c in range(d)])
    tgt_dim = _rref_rank(tgt_vecs, mp)
    contradiction = is_const_shift and b11["all_innovations_rank_le_1"] and b11["surviving_outside_span"] == 0 and tgt_dim == d
    return {"mode": mode, "outcome": "contradiction_at_step_d", "steps": steps, "dropped": dropped_total, "alpha_shift": alpha, "is_const_shift": is_const_shift, "bilinear_11": b11, "target_11_dim": tgt_dim, "contradiction_verified": contradiction, "passed": contradiction}


def _build_quaternion_8mult(circ: ArithCircuit, x_ids: tuple[int, ...], y_ids: tuple[int, ...]) -> list[int]:
    x0, x1, x2, x3 = x_ids; y0, y1, y2, y3 = y_ids
    q1 = circ.prod((circ.sum(((x0, 1), (x1, 1))), circ.sum(((y0, 1), (y1, 1)))))
    q2 = circ.prod((circ.sum(((x3, 1), (x2, -1))), circ.sum(((y2, 1), (y3, -1)))))
    q3 = circ.prod((circ.sum(((x1, 1), (x0, -1))), circ.sum(((y2, 1), (y3, 1)))))
    q4 = circ.prod((circ.sum(((x2, 1), (x3, 1))), circ.sum(((y1, 1), (y0, -1)))))
    q5 = circ.prod((circ.sum(((x1, 1), (x3, 1))), circ.sum(((y1, 1), (y2, 1)))))
    q6 = circ.prod((circ.sum(((x1, 1), (x3, -1))), circ.sum(((y1, 1), (y2, -1)))))
    q7 = circ.prod((circ.sum(((x0, 1), (x2, 1))), circ.sum(((y0, 1), (y3, -1)))))
    q8 = circ.prod((circ.sum(((x0, 1), (x2, -1))), circ.sum(((y0, 1), (y3, 1)))))
    h = Fraction(1, 2)
    return [circ.sum(((q2, 1), (q7, h), (q8, h), (q5, -h), (q6, -h))), circ.sum(((q1, 1), (q5, -h), (q6, -h), (q7, -h), (q8, -h))), circ.sum(((q3, -1), (q5, h), (q6, -h), (q7, h), (q8, -h))), circ.sum(((q4, -1), (q5, h), (q6, -h), (q7, -h), (q8, h)))]


def _build_octonion_32mult(circ: ArithCircuit, x_ids: tuple[int, ...], y_ids: tuple[int, ...]) -> list[int]:
    a, b, c, d = x_ids[:4], x_ids[4:], y_ids[:4], y_ids[4:]
    conj = lambda q: (q[0], circ.sum(((q[1], -1),)), circ.sum(((q[2], -1),)), circ.sum(((q[3], -1),)))
    ac, db, da, bc = _build_quaternion_8mult(circ, a, c), _build_quaternion_8mult(circ, conj(d), b), _build_quaternion_8mult(circ, d, a), _build_quaternion_8mult(circ, b, conj(c))
    return [circ.sum(((ac[i], 1), (db[i], -1))) for i in range(4)] + [circ.sum(((da[i], 1), (bc[i], 1))) for i in range(4)]


def division_algebra_targets(d: int) -> list[Poly]:
    if d == 2:
        x0, x1, y0, y1 = (poly_var(i) for i in range(4))
        return [poly_sub(poly_mul(x0, y0), poly_mul(x1, y1)), poly_add(poly_mul(x0, y1), poly_mul(x1, y0))]
    if d == 4:
        x, y = [poly_var(i) for i in range(4)], [poly_var(4 + i) for i in range(4)]
        return [
            poly_sub(poly_sub(poly_sub(poly_mul(x[0], y[0]), poly_mul(x[1], y[1])), poly_mul(x[2], y[2])), poly_mul(x[3], y[3])),
            poly_sub(poly_add(poly_add(poly_mul(x[0], y[1]), poly_mul(x[1], y[0])), poly_mul(x[2], y[3])), poly_mul(x[3], y[2])),
            poly_add(poly_add(poly_sub(poly_mul(x[0], y[2]), poly_mul(x[1], y[3])), poly_mul(x[2], y[0])), poly_mul(x[3], y[1])),
            poly_add(poly_sub(poly_add(poly_mul(x[0], y[3]), poly_mul(x[1], y[2])), poly_mul(x[2], y[1])), poly_mul(x[3], y[0])),
        ]
    if d == 8:
        sgn = [[0] * 8 for _ in range(8)]
        for i in range(8):
            sgn[0][i] = sgn[i][0] = 1
        for i in range(1, 8):
            sgn[i][i] = -1
        for a, b, c in ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)):
            sgn[a][b] = sgn[b][c] = sgn[c][a] = 1; sgn[b][a] = sgn[c][b] = sgn[a][c] = -1
        outs = [poly_zero() for _ in range(8)]
        for p in range(8):
            for q in range(8):
                outs[p ^ q] = poly_add(outs[p ^ q], poly_scale(poly_mul(poly_var(p), poly_var(8 + q)), sgn[p][q]))
        return outs
    raise ValueError(f"Unsupported division algebra dimension {d}")


def build_adversarial_nested_circuit(base_circ: ArithCircuit, x1_vars: tuple[int, ...], x2_vars: tuple[int, ...], seed: int = 0) -> ArithCircuit:
    """Inject high-degree cancelling gadgets, repeated factors, and nested nonlinear inputs."""
    rng = random.Random(seed)
    circ = ArithCircuit(base_circ.n_vars, base_circ.var_names, base_circ.mod_p)
    one, r_pool = circ.const(1), [circ.var(v) for v in x2_vars]
    for _ in range(3):
        u, v = rng.choice(r_pool), rng.choice(r_pool)
        r_pool.append(circ.prod((circ.sum(((u, 1), (one, 1))), circ.sum(((v, 1), (one, -1))))))

    gmap: list[int] = []
    prod_idx = 0
    for g in base_circ.gates:
        if g.kind == "var":
            assert g.var_idx is not None
            gmap.append(circ.var(g.var_idx))
        elif g.kind == "const":
            gmap.append(circ.const(g.const))
        elif g.kind == "sum":
            gmap.append(circ.sum([(gmap[c], w) for c, w in g.terms]))
        else:
            fa = gmap[g.factors[0]]
            for next_fid in g.factors[1:]:
                fb = gmap[next_fid]
                mode = (prod_idx + seed) % 3
                prod_idx += 1
                if mode == 0:
                    w = rng.choice(r_pool)
                    terms = [(circ.prod((circ.sum(((one, 1), (fa, s1))), circ.sum(((one, 1), (fb, s1))), circ.sum(((one, 1), (w, s2))))), 1) for s1 in (1, -1) for s2 in (1, -1)] + [(circ.const(-4), 1)]
                    rep = circ.sum(((circ.prod((fa, fa, circ.sum(((one, 1), (w, 1))))), 1), (circ.prod((fa, fa, circ.sum(((one, 1), (w, -1))))), 1), (circ.prod((fa, fa)), -2)))
                    fa = circ.sum(((circ.sum(terms), Fraction(1, 4)), (rep, 1)))
                elif mode == 1:
                    w1, w2 = rng.choice(r_pool), rng.choice(r_pool)
                    acc_t: list[tuple[int, int | Fraction]] = [(circ.const(-8), 1)]
                    for s3, s4 in itertools.product((1, -1), repeat=2):
                        acc_t.append((circ.prod((circ.sum(((one, 1), (fa, 1))), circ.sum(((one, 1), (fb, 1))), circ.sum(((one, 1), (w1, s3))), circ.sum(((one, 1), (w2, s4))))), 1))
                        acc_t.append((circ.prod((circ.sum(((one, 1), (fa, -1))), circ.sum(((one, 1), (fb, -1))), circ.sum(((one, 1), (w1, -s3))), circ.sum(((one, 1), (w2, -s4))))), 1))
                    fa = circ.sum(((circ.sum(acc_t), Fraction(1, 8)),))
                else:
                    nl1, nl2, s1 = rng.choice(r_pool), rng.choice(r_pool), rng.choice((-1, 1))
                    p_pert = circ.prod((circ.sum(((fa, 1), (nl1, s1))), circ.sum(((fb, 1), (nl2, s1)))))
                    fa = circ.sum(((p_pert, 1), (circ.prod((fa, nl2)), -s1), (circ.prod((nl1, fb)), -s1), (circ.prod((nl1, nl2)), -1)))
            gmap.append(fa)
    circ.set_outputs([gmap[o] for o in base_circ.outputs])
    return circ


def verify_adversarial_elimination_suite() -> dict[str, Any]:
    results: dict[str, Any] = {}
    for d, label in ((2, "C_d2"), (4, "H_d4"), (8, "O_d8")):
        n_vars = 2 * d + 3
        names = tuple([f"x{i}" for i in range(d)] + [f"y{i}" for i in range(d)] + ["z0", "z1", "z2"])
        base = ArithCircuit(n_vars, names)
        x_ids, y_ids = tuple(base.var(i) for i in range(d)), tuple(base.var(d + i) for i in range(d))
        if d == 2:
            p1, p2 = base.prod((x_ids[0], y_ids[0])), base.prod((x_ids[1], y_ids[1]))
            d_outs = [base.sum(((p1, 1), (p2, -1))), base.sum(((base.prod((base.sum(((x_ids[0], 1), (x_ids[1], 1))), base.sum(((y_ids[0], 1), (y_ids[1], 1))))), 1), (p1, -1), (p2, -1)))]
        elif d == 4:
            d_outs = _build_quaternion_8mult(base, x_ids, y_ids)
        else:
            d_outs = _build_octonion_32mult(base, x_ids, y_ids)
        z0, z1, z2 = base.var(2 * d), base.var(2 * d + 1), base.var(2 * d + 2)
        base.set_outputs(d_outs + [base.prod((z0, z1)), base.prod((base.sum(((z0, 1), (z1, 1))), z2))])

        d_tgts = division_algebra_targets(d)
        psi_tgts = [poly_mul(poly_var(2 * d), poly_var(2 * d + 1)), poly_mul(poly_add(poly_var(2 * d), poly_var(2 * d + 1)), poly_var(2 * d + 2))]
        adv = build_adversarial_nested_circuit(base, tuple(range(d)), tuple(range(d, 2 * d + 3)), seed=100 + d)
        exact_check = verify_circuit_exact(adv, d_tgts + psi_tgts, seed=d)
        elim = run_topological_elimination(adv, tuple(range(d)), tuple(range(d, 2 * d)), tuple(range(2 * d, n_vars)), d_tgts, psi_tgts)
        results[label] = {"adv_exact_error": str(exact_check["max_abs_error"]), "adv_products": adv.product_count, "adv_max_fanin": adv.max_fanin, "elim_outcome": elim.get("outcome"), "dropped": elim.get("dropped"), "passed": exact_check["exact"] and elim["passed"]}

    m2_tgts, _ = m2_a22_zero_targets()
    m2_adv = build_adversarial_nested_circuit(build_m2_a22_zero_exact_circuit(), (5, 6), (0, 1, 2, 3, 4), seed=77)
    m2_exact = verify_circuit_exact(m2_adv, m2_tgts, seed=77)
    a11, a21, b11, b12 = (poly_var(i) for i in (0, 2, 3, 4))
    psi_212 = [poly_mul(a11, b11), poly_mul(a11, b12), poly_mul(a21, b11), poly_mul(a21, b12)]
    m2_elim = run_topological_elimination(m2_adv, (5, 6), (0, 1, 2, 3, 4), (), m2_tgts, psi_212, mode="m2_a22_zero")
    results["M2_a22_zero"] = {"adv_exact_error": str(m2_exact["max_abs_error"]), "adv_products": m2_adv.product_count, "dropped": m2_elim.get("dropped"), "psi_products": m2_elim.get("psi_products"), "passed": m2_exact["exact"] and m2_elim["passed"]}

    b2_circ = ArithCircuit(4, ("x0", "x1", "y0", "y1"))
    x0, x1, y0, y1 = (b2_circ.var(i) for i in range(4))
    q1 = b2_circ.prod((b2_circ.affine(((x0, 1),), -3), b2_circ.affine(((y0, 2),), 1)))
    q2 = b2_circ.prod((b2_circ.affine(((x1, 1), (q1, 1)), 5), b2_circ.affine(((y1, 1),), -2)))
    b2_circ.set_outputs((q1, q2))
    b2_elim = run_topological_elimination(b2_circ, (0, 1), (2, 3), (), division_algebra_targets(2), ())
    results["Branch2_alpha_contradiction"] = {"outcome": b2_elim.get("outcome"), "alpha_shift": [str(a) for a in b2_elim.get("alpha_shift", [])], "innovation_ranks": b2_elim.get("bilinear_11", {}).get("innovation_ranks"), "contradiction_verified": b2_elim.get("contradiction_verified"), "passed": b2_elim["passed"] and b2_elim.get("alpha_shift") == [Fraction(3), Fraction(-5)]}
    return {"cases": results, "passed": all(v["passed"] for v in results.values())}


# ---------------------------------------------------------------------------
# 6. Follow-Up Diagnostic: M_2|_{ker l} 6-Orbit Classification (Q & F_2)
# ---------------------------------------------------------------------------

def _det3_poly(s: list[list[Poly]]) -> Poly:
    return poly_add(
        poly_sub(poly_mul(s[0][0], poly_sub(poly_mul(s[1][1], s[2][2]), poly_mul(s[1][2], s[2][1]))), poly_mul(s[0][1], poly_sub(poly_mul(s[1][0], s[2][2]), poly_mul(s[1][2], s[2][0])))),
        poly_mul(s[0][2], poly_sub(poly_mul(s[1][0], s[2][1]), poly_mul(s[1][1], s[2][0]))),
    )


def _all_f2_rank1_products_7() -> set[frozenset[tuple[int, int]]]:
    lforms = [[(mask >> i) & 1 for i in range(7)] for mask in range(1, 1 << 7)]
    prods: set[frozenset[tuple[int, int]]] = set()
    for i, l1 in enumerate(lforms):
        for l2 in lforms[i:]:
            terms: set[tuple[int, int]] = set()
            for a in range(7):
                if l1[a]:
                    for b in range(7):
                        if l2[b]:
                            k = (min(a, b), max(a, b))
                            terms.remove(k) if k in terms else terms.add(k)
            prods.add(frozenset(terms))
    return prods


def classify_m2_hyperplane_orbits() -> dict[str, Any]:
    """Classify all 6 hyperplane orbits of M_2|_{ker l} over Q (Fraction) and F_2."""
    a11, a12, a21, a22, b11, b12, b21, b22 = (poly_var(i) for i in range(8))
    base_m2 = [poly_add(poly_mul(a11, b11), poly_mul(a12, b21)), poly_add(poly_mul(a11, b12), poly_mul(a12, b22)), poly_add(poly_mul(a21, b11), poly_mul(a22, b21)), poly_add(poly_mul(a21, b12), poly_mul(a22, b22))]
    orbits = [("Orbit 1: a22=0", 3, poly_zero()), ("Orbit 2: a11+a22=0", 3, poly_scale(a11, -1)), ("Orbit 3a: a11+b22=0", 7, poly_scale(a11, -1)), ("Orbit 3b: a11+b11=0", 4, poly_scale(a11, -1)), ("Orbit 4: a11+a22+b11=0", 4, poly_scale(poly_add(a11, a22), -1)), ("Orbit 5: trA+trB=0", 7, poly_scale(poly_add(poly_add(a11, a22), b11), -1))]
    deg3_mons = [tuple((idx, e) for idx, e in enumerate(exps) if e > 0) for exps in itertools.product(range(4), repeat=4) if sum(exps) == 3]
    f2_rank1_set, report = _all_f2_rank1_products_7(), {}

    for name, drop_idx, repl_poly in orbits:
        vars_left = [v for v in range(8) if v != drop_idx]
        idx_map = {v: k for k, v in enumerate(vars_left)}
        polys = [poly_substitute(p, {drop_idx: repl_poly}) for p in base_m2]
        mons = sorted({m for p in polys for m in p})
        dim_w = _rref_rank([[p.get(m, Fraction(0)) for m in mons] for p in polys])
        h_mats = [[[Fraction(0)] * 7 for _ in range(7)] for _ in range(4)]
        h_lin = [[poly_zero() for _ in range(7)] for _ in range(7)]
        for k, p in enumerate(polys):
            gk = poly_var(k)
            for m, c in p.items():
                if len(m) == 1:
                    ii = idx_map[m[0][0]]
                    h_mats[k][ii][ii] += c; h_lin[ii][ii] = poly_add(h_lin[ii][ii], poly_scale(gk, c))
                else:
                    ii, jj = idx_map[m[0][0]], idx_map[m[1][0]]; half = c / 2
                    h_mats[k][ii][jj] += half; h_mats[k][jj][ii] += half
                    h_lin[ii][jj] = poly_add(h_lin[ii][jj], poly_scale(gk, half))
                    h_lin[jj][ii] = poly_add(h_lin[jj][ii], poly_scale(gk, half))

        min_r, max_r = 99, 0
        for g in itertools.product((-1, 0, 1, 2), repeat=4):
            if any(g):
                rk = _rref_rank([[sum(g[k] * h_mats[k][r][c] for k in range(4)) for c in range(7)] for r in range(7)])
                min_r, max_r = min(min_r, rk), max(max_r, rk)

        minors = [d3 for rows in itertools.combinations(range(7), 3) for cols in itertools.combinations(range(7), 3) if rows <= cols and (d3 := _det3_poly([[h_lin[r][c] for c in cols] for r in rows]))]
        deg3_rank = _rref_rank([[mp.get(mon, Fraction(0)) for mon in deg3_mons] for mp in minors])

        polys_f2 = [poly_norm(p, mod_p=2) for p in polys]
        mons_f2 = sorted({m for p in polys_f2 for m in p})
        dim_w_f2 = _rref_rank([[p.get(m, Fraction(0)) for m in mons_f2] for p in polys_f2], mod_p=2)
        alt_ranks, has_f2_prod = [], False
        for g in itertools.product((0, 1), repeat=4):
            if not any(g):
                continue
            comb = poly_zero()
            for k in range(4):
                if g[k]:
                    comb = poly_add(comb, polys_f2[k], mod_p=2)
            amat, pairs_set = [[Fraction(0)] * 7 for _ in range(7)], set()
            for m in comb:
                if len(m) == 1:
                    pairs_set.add((idx_map[m[0][0]], idx_map[m[0][0]]))
                else:
                    ii, jj = idx_map[m[0][0]], idx_map[m[1][0]]
                    pairs_set.add((min(ii, jj), max(ii, jj))); amat[ii][jj] = amat[jj][ii] = Fraction(1)
            alt_ranks.append(_rref_rank(amat, mod_p=2))
            if frozenset(pairs_set) in f2_rank1_set:
                has_f2_prod = True

        report[name] = {
            "dimW": dim_w, "min_quad_rank": min_r, "max_quad_rank": max_r,
            "minor3_deg3_rank": deg3_rank, "nullstellensatz_no_rank2": deg3_rank == 20,
            "has_rank_ge_4": max_r >= 4, "lemma_e13_applies": (deg3_rank == 20) and (max_r >= 4),
            "dimW_F2": dim_w_f2, "min_alt_rank_F2": min(alt_ranks), "max_alt_rank_F2": max(alt_ranks),
            "has_F2_linear_product": has_f2_prod,
        }

    expected_e13 = {"Orbit 1: a22=0": False, "Orbit 2: a11+a22=0": True, "Orbit 3a: a11+b22=0": False, "Orbit 3b: a11+b11=0": True, "Orbit 4: a11+a22+b11=0": True, "Orbit 5: trA+trB=0": True}
    passed = all(report[k]["dimW"] == 4 and report[k]["dimW_F2"] == 4 and report[k]["lemma_e13_applies"] == expected_e13[k] and report[k]["has_F2_linear_product"] == (not expected_e13[k]) for k in expected_e13)
    return {"orbits": report, "passed": passed}


# ---------------------------------------------------------------------------
# 7. Master Summary Helper
# ---------------------------------------------------------------------------

def run_all_verifications() -> dict[str, Any]:
    r_plus_3c, exact_vs_approx = verify_optimal_r_plus_3c_suite(), verify_exact_vs_approx_separation()
    topo_elim, orbits = verify_adversarial_elimination_suite(), classify_m2_hyperplane_orbits()
    return {"all_passed": r_plus_3c["passed"] and exact_vs_approx["passed"] and topo_elim["passed"] and orbits["passed"], "optimal_r_plus_3c": r_plus_3c, "exact_vs_approx": exact_vs_approx, "topological_elimination": topo_elim, "orbit_classification_6": orbits}
