"""
Exact Symbolic & Adversarial Verification Companion for
arXiv:2611.23622v1 (`C_infty(M_2) = 7` over EVERY field `F`, including
`char(F) = 2` / `F_2`), 6-Orbit Classification, Theorem 1.6 Audit, Pure-Cube &
`F_2` Rank-1 Checks, Singular-Line Partial Homogenization Obstructions on
Orbit 3a, and characteristic-2 branch Lemmas 3.2 & 6.2.

Pure Python standard library + local `unbounded_fanin_verify` only.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
from typing import Any

try:
    from . import unbounded_fanin_verify as uv
except ImportError:
    import unbounded_fanin_verify as uv

Poly = uv.Poly

M2_VAR_NAMES: tuple[str, ...] = ("a11", "a12", "a21", "a22", "b11", "b12", "b21", "b22")
ORBIT_KEYS: tuple[str, ...] = ("orbit1", "orbit2", "orbit3a", "orbit3b", "orbit4", "orbit5")


def _m2_orbit_spec(orbit_key: str, mod_p: int | None = None) -> tuple[int, Poly, tuple[str, ...]]:
    a11, a22, b11 = uv.poly_var(0, mod_p), uv.poly_var(3, mod_p), uv.poly_var(4, mod_p)
    specs: dict[str, tuple[int, Poly]] = {
        "orbit1": (3, uv.poly_zero()),
        "orbit2": (3, uv.poly_scale(a11, -1, mod_p)),
        "orbit3a": (7, uv.poly_scale(a11, -1, mod_p)),
        "orbit3b": (4, uv.poly_scale(a11, -1, mod_p)),
        "orbit4": (4, uv.poly_scale(uv.poly_add(a11, a22, mod_p), -1, mod_p)),
        "orbit5": (7, uv.poly_scale(uv.poly_add(uv.poly_add(a11, a22, mod_p), b11, mod_p), -1, mod_p)),
    }
    if orbit_key not in specs:
        raise ValueError(f"Unknown orbit key {orbit_key!r}")
    drop_idx, repl_poly = specs[orbit_key]
    var_names = tuple(name for i, name in enumerate(M2_VAR_NAMES) if i != drop_idx)
    return drop_idx, repl_poly, var_names


def m2_full_targets(mod_p: int | None = None) -> tuple[list[Poly], tuple[str, ...]]:
    a11, a12, a21, a22, b11, b12, b21, b22 = (uv.poly_var(i, mod_p) for i in range(8))
    polys = [
        uv.poly_add(uv.poly_mul(a11, b11, mod_p), uv.poly_mul(a12, b21, mod_p), mod_p),
        uv.poly_add(uv.poly_mul(a11, b12, mod_p), uv.poly_mul(a12, b22, mod_p), mod_p),
        uv.poly_add(uv.poly_mul(a21, b11, mod_p), uv.poly_mul(a22, b21, mod_p), mod_p),
        uv.poly_add(uv.poly_mul(a21, b12, mod_p), uv.poly_mul(a22, b22, mod_p), mod_p),
    ]
    return polys, M2_VAR_NAMES


def m2_orbit_targets(orbit_key: str, mod_p: int | None = None) -> tuple[list[Poly], tuple[str, ...]]:
    drop_idx, repl_poly, var_names = _m2_orbit_spec(orbit_key, mod_p=mod_p)
    base, _ = m2_full_targets(mod_p=mod_p)
    vars_left = [v for v in range(8) if v != drop_idx]
    remap = {v: uv.poly_var(idx, mod_p) for idx, v in enumerate(vars_left)}
    targets = [
        uv.poly_substitute(uv.poly_substitute(p, {drop_idx: repl_poly}, mod_p), remap, mod_p)
        for p in base
    ]
    return targets, var_names


# ---------------------------------------------------------------------------
# 1. Exact 7-Gate Strassen ArithCircuit for M_2
# ---------------------------------------------------------------------------

def build_strassen_m2_exact_circuit(mod_p: int | None = None) -> uv.ArithCircuit:
    """Build exact 7-product Strassen Def A.1 ArithCircuit for M_2 over any field."""
    circ = uv.ArithCircuit(8, M2_VAR_NAMES, mod_p=mod_p)
    a11, a12, a21, a22, b11, b12, b21, b22 = (circ.var(i) for i in range(8))
    m1 = circ.prod((circ.sum(((a11, 1), (a22, 1))), circ.sum(((b11, 1), (b22, 1)))))
    m2 = circ.prod((circ.sum(((a21, 1), (a22, 1))), b11))
    m3 = circ.prod((a11, circ.sum(((b12, 1), (b22, -1)))))
    m4 = circ.prod((a22, circ.sum(((b21, 1), (b11, -1)))))
    m5 = circ.prod((circ.sum(((a11, 1), (a12, 1))), b22))
    m6 = circ.prod((circ.sum(((a21, 1), (a11, -1))), circ.sum(((b11, 1), (b12, 1)))))
    m7 = circ.prod((circ.sum(((a12, 1), (a22, -1))), circ.sum(((b21, 1), (b22, 1)))))
    c11 = circ.sum(((m1, 1), (m4, 1), (m5, -1), (m7, 1)))
    c12 = circ.sum(((m3, 1), (m5, 1)))
    c21 = circ.sum(((m2, 1), (m4, 1)))
    c22 = circ.sum(((m1, 1), (m2, -1), (m3, 1), (m6, 1)))
    circ.set_outputs((c11, c12, c21, c22))
    return circ


def verify_strassen_m2_suite() -> dict[str, Any]:
    results: dict[str, Any] = {}
    for label, mp in (("Q", None), ("F2", 2), ("F3", 3), ("F5", 5)):
        tgts, _ = m2_full_targets(mod_p=mp)
        circ = build_strassen_m2_exact_circuit(mod_p=mp)
        res = uv.verify_circuit_exact(circ, tgts, mod_p=mp, num_random_checks=12, seed=10 + (mp or 0))
        res["passed"] = res["exact"] and res["max_abs_error"] == 0 and res["max_eval_error"] == 0 and res["product_count"] == 7
        results[label] = res
    return {"fields": results, "passed": all(v["passed"] for v in results.values())}


# ---------------------------------------------------------------------------
# 2. Orbit Upper Bounds (6-Gate for Orbits 1,2,3a; 7-Gate for 3b,4,5) & Thm 1.6 Audit
# ---------------------------------------------------------------------------

def _specialize_circuit_linear(
    base_circ: uv.ArithCircuit,
    drop_idx: int,
    repl_terms: tuple[tuple[int, int], ...],
    var_names: tuple[str, ...],
) -> uv.ArithCircuit:
    """Substitute variable drop_idx -> sum(coeff * var) and simplify removable gates."""
    mp = base_circ.mod_p
    vars_left = [v for v in range(base_circ.n_vars) if v != drop_idx]
    idx_map = {v: i for i, v in enumerate(vars_left)}
    tmp = uv.ArithCircuit(len(vars_left), var_names, mod_p=mp)
    gmap: list[int] = []
    for g in base_circ.gates:
        if g.kind == "var":
            assert g.var_idx is not None
            if g.var_idx == drop_idx:
                gmap.append(tmp.sum([(tmp.var(idx_map[v]), w) for v, w in repl_terms]))
            else:
                gmap.append(tmp.var(idx_map[g.var_idx]))
        elif g.kind == "const":
            gmap.append(tmp.const(g.const))
        elif g.kind == "sum":
            gmap.append(tmp.sum([(gmap[c], w) for c, w in g.terms]))
        else:
            gmap.append(tmp.prod([gmap[c] for c in g.factors]))
    tmp.set_outputs([gmap[o] for o in base_circ.outputs])
    clean, _ = uv.simplify_circuit(tmp)
    return clean


def build_algorithm_m_circuit(mod_p: int | None = None) -> uv.ArithCircuit:
    """Build Theorem 1.6(a)(ii) 7-product Algorithm M over arbitrary field F."""
    circ = uv.ArithCircuit(8, M2_VAR_NAMES, mod_p=mod_p)
    a11, a12, a21, a22, b11, b12, b21, b22 = (circ.var(i) for i in range(8))
    p1 = circ.prod((a21, circ.sum(((a12, 1), (a22, -1), (b12, 1)))))
    p2 = circ.prod((circ.sum(((a21, 1), (b22, 1))), circ.sum(((a12, 1), (a22, -1)))))
    p3 = circ.prod((circ.sum(((b22, 1), (b21, -1))), circ.sum(((a12, 1), (b11, 1)))))
    p4 = circ.prod((circ.sum(((a11, 1), (b22, 1), (b21, -1))), b11))
    p5 = circ.prod((a11, b12))
    p6 = circ.prod((a12, b22))
    p7 = circ.prod((circ.sum(((a21, 1), (b22, 1), (b21, -1))), circ.sum(((a12, 1), (a22, -1), (b11, 1)))))
    c11 = circ.sum(((p3, -1), (p4, 1), (p6, 1)))
    c12 = circ.sum(((p5, 1), (p6, 1)))
    c21 = circ.sum(((p2, -1), (p3, -1), (p6, 1), (p7, 1)))
    c22 = circ.sum(((p1, 1), (p2, -1), (p6, 1)))
    circ.set_outputs((c11, c12, c21, c22))
    return circ


def build_r_i_circuit(param_i: Fraction | int = 1, mod_p: int | None = None) -> uv.ArithCircuit:
    """Build Theorem 1.6(a)(iv) 7-product family R_I over F (param_i != 0)."""
    iv = uv._norm(param_i, mod_p)
    if iv == 0:
        raise ValueError("R_I requires I != 0")
    inv_i = uv._norm(Fraction(1) / iv, mod_p) if mod_p is None else Fraction(pow(int(iv), -1, mod_p))
    circ = uv.ArithCircuit(8, M2_VAR_NAMES, mod_p=mod_p)
    a11, a12, a21, a22, b11, b12, b21, b22 = (circ.var(i) for i in range(8))
    p1 = circ.prod((a11, circ.sum(((a12, 1), (b11, 1), (b12, 1)))))
    p2 = circ.prod((a12, circ.sum(((a11, 1), (b21, -1), (b22, -1)))))
    p3 = circ.prod((a21, circ.sum(((a22, 1), (b11, 1), (b12, iv)))))
    p4 = circ.prod((a22, circ.sum(((a21, 1), (b21, -1), (b22, -iv)))))
    p5 = circ.prod((b11, b22))
    p6 = circ.prod((circ.sum(((a11, 1), (b22, -1))), circ.sum(((a12, 1), (b11, 1)))))
    p7 = circ.prod((circ.sum(((a21, 1), (b22, -iv))), circ.sum(((a22, 1), (b11, 1)))))
    c11 = circ.sum(((p2, -1), (p5, 1), (p6, 1)))
    c12 = circ.sum(((p1, 1), (p5, -1), (p6, -1)))
    c21 = circ.sum(((p4, -1), (p5, iv), (p7, 1)))
    c22 = circ.sum(((p3, inv_i), (p7, -inv_i), (p5, -1)))
    circ.set_outputs((c11, c12, c21, c22))
    return circ


def build_orbit_6gate_circuit(orbit_key: str, mod_p: int | None = None) -> uv.ArithCircuit:
    """Build exact 6-product Def A.1 ArithCircuit for Orbit 1, Orbit 2, or Orbit 3a."""
    if orbit_key not in ("orbit1", "orbit2", "orbit3a"):
        raise ValueError(f"Exact 6-gate Theorem 1.6 restriction applies to orbit1/orbit2/orbit3a, got {orbit_key!r}")
    _, _, var_names = _m2_orbit_spec(orbit_key, mod_p=mod_p)
    if orbit_key == "orbit1":
        return _specialize_circuit_linear(build_strassen_m2_exact_circuit(mod_p=mod_p), 3, (), var_names)
    if orbit_key == "orbit2":
        return _specialize_circuit_linear(build_strassen_m2_exact_circuit(mod_p=mod_p), 3, ((0, -1),), var_names)
    # Orbit 3a (a11 + b22 = 0): row-swap A -> X*A maps P2=(a21+b22)(a12-a22) to (a11+b22)(a22-a12)=0
    circ = uv.ArithCircuit(7, var_names, mod_p=mod_p)
    a11, a12, a21, a22, b11, b12, b21 = (circ.var(i) for i in range(7))
    p1 = circ.prod((a11, circ.sum(((a22, 1), (a12, -1), (b12, 1)))))
    p3 = circ.prod((circ.sum(((a11, -1), (b21, -1))), circ.sum(((a22, 1), (b11, 1)))))
    p4 = circ.prod((circ.sum(((a21, 1), (a11, -1), (b21, -1))), b11))
    p5 = circ.prod((a21, b12))
    p6 = circ.prod((a22, circ.sum(((a11, -1),))))
    p7 = circ.prod((circ.sum(((b21, -1),)), circ.sum(((a22, 1), (a12, -1), (b11, 1)))))
    c11 = circ.sum(((p3, -1), (p6, 1), (p7, 1)))
    c12 = circ.sum(((p1, 1), (p6, 1)))
    c21 = circ.sum(((p3, -1), (p4, 1), (p6, 1)))
    c22 = circ.sum(((p5, 1), (p6, 1)))
    circ.set_outputs((c11, c12, c21, c22))
    return circ


def build_orbit_upper_bound_circuit(orbit_key: str, mod_p: int | None = None) -> uv.ArithCircuit:
    """Build 6-gate circuit for Orbits 1,2,3a and 7-gate restricted Strassen for Orbits 3b,4,5."""
    if orbit_key in ("orbit1", "orbit2", "orbit3a"):
        return build_orbit_6gate_circuit(orbit_key, mod_p=mod_p)
    drop_idx, _, var_names = _m2_orbit_spec(orbit_key, mod_p=mod_p)
    repl_map: dict[str, tuple[tuple[int, int], ...]] = {
        "orbit3b": ((0, -1),),
        "orbit4": ((0, -1), (3, -1)),
        "orbit5": ((0, -1), (3, -1), (4, -1)),
    }
    if orbit_key not in repl_map:
        raise ValueError(f"Unknown orbit key {orbit_key!r}")
    return _specialize_circuit_linear(build_strassen_m2_exact_circuit(mod_p=mod_p), drop_idx, repl_map[orbit_key], var_names)


def _classify_linear_form_8(coeffs: list[Fraction], mod_p: int | None = None) -> str:
    """Classify tr(U A + V B) by {rk(U), rk(V)} and V*U == 0."""
    u = [[uv._norm(coeffs[0], mod_p), uv._norm(coeffs[2], mod_p)], [uv._norm(coeffs[1], mod_p), uv._norm(coeffs[3], mod_p)]]
    v = [[uv._norm(coeffs[4], mod_p), uv._norm(coeffs[6], mod_p)], [uv._norm(coeffs[5], mod_p), uv._norm(coeffs[7], mod_p)]]
    rk_u, rk_v = uv._rref_rank(u, mod_p), uv._rref_rank(v, mod_p)
    pair = (min(rk_u, rk_v), max(rk_u, rk_v))
    if pair == (0, 1):
        return "orbit1"
    if pair == (0, 2):
        return "orbit2"
    if pair == (1, 1):
        vu = [[uv._norm(v[i][0] * u[0][j] + v[i][1] * u[1][j], mod_p) for j in range(2)] for i in range(2)]
        return "orbit3a" if all(vu[i][j] == 0 for i in range(2) for j in range(2)) else "orbit3b"
    if pair == (1, 2):
        return "orbit4"
    if pair == (2, 2):
        return "orbit5"
    return "zero"


def _circuit_factor_orbits(circ: uv.ArithCircuit) -> set[str]:
    polys = circ.evaluate_gate_polys()
    seen: set[str] = set()
    for g in circ.gates:
        if g.kind == "prod":
            for fid in g.factors:
                p = polys[fid]
                coeffs = [p.get(((i, 1),), Fraction(0)) for i in range(8)]
                seen.add(_classify_linear_form_8(coeffs, circ.mod_p))
    return seen


def build_waksman_m2_circuit(mod_p: int | None = None) -> uv.ArithCircuit:
    """Build Theorem G.3 (Waksman 1970) 7-product commutative M_2 circuit over char(F) != 2."""
    if mod_p == 2:
        raise ValueError("Waksman circuit divides by 2 (requires char != 2)")
    circ = uv.ArithCircuit(8, M2_VAR_NAMES, mod_p=mod_p)
    a11, a12, a21, a22, b11, b12, b21, b22 = (circ.var(i) for i in range(8))
    p1 = circ.prod((circ.sum(((a11, 1), (b21, 1))), circ.sum(((a12, 1), (b11, 1)))))
    p2 = circ.prod((circ.sum(((a11, 1), (b21, -1))), circ.sum(((a12, 1), (b11, -1)))))
    p3 = circ.prod((circ.sum(((a21, 1), (b22, 1))), circ.sum(((a22, 1), (b12, 1)))))
    p4 = circ.prod((circ.sum(((a21, 1), (b22, -1))), circ.sum(((a22, 1), (b12, -1)))))
    p5 = circ.prod((circ.sum(((a11, 1), (b22, 1))), circ.sum(((a12, 1), (b12, 1)))))
    p6 = circ.prod((circ.sum(((a11, 1), (b22, -1))), circ.sum(((a12, 1), (b12, -1)))))
    p7 = circ.prod((circ.sum(((a21, 1), (b21, 1))), circ.sum(((a22, 1), (b11, 1)))))
    h = Fraction(1, 2)
    c11 = circ.sum(((p1, h), (p2, -h)))
    c22 = circ.sum(((p3, h), (p4, -h)))
    c12 = circ.sum(((p5, h), (p6, -h)))
    c21 = circ.sum(((p7, 1), (p1, -h), (p2, -h), (p3, -h), (p4, -h), (p5, h), (p6, h)))
    circ.set_outputs((c11, c12, c21, c22))
    return circ


def audit_theorem_1_6_factor_orbits() -> dict[str, Any]:
    """Verify Algorithm M, R_I, and Waksman exactness and confirm all Thm 1.6 factors lie only in Orbits 1,2,3a."""
    tgts_q, _ = m2_full_targets()
    alg_m_ok = uv.verify_circuit_exact(build_algorithm_m_circuit(), tgts_q, seed=21)["exact"]
    ri_ok = all(uv.verify_circuit_exact(build_r_i_circuit(val), tgts_q, seed=22)["exact"] for val in (1, 2, -1))
    wak_ok = uv.verify_circuit_exact(build_waksman_m2_circuit(), tgts_q, seed=25)["exact"]
    alg_m_f3 = uv.verify_circuit_exact(build_algorithm_m_circuit(mod_p=3), m2_full_targets(mod_p=3)[0], mod_p=3, seed=23)["exact"]
    ri_f5 = uv.verify_circuit_exact(build_r_i_circuit(2, mod_p=5), m2_full_targets(mod_p=5)[0], mod_p=5, seed=24)["exact"]
    wak_f3 = uv.verify_circuit_exact(build_waksman_m2_circuit(mod_p=3), m2_full_targets(mod_p=3)[0], mod_p=3, seed=26)["exact"]
    wak_f5 = uv.verify_circuit_exact(build_waksman_m2_circuit(mod_p=5), m2_full_targets(mod_p=5)[0], mod_p=5, seed=27)["exact"]

    orbits_strassen = _circuit_factor_orbits(build_strassen_m2_exact_circuit())
    orbits_alg_m = _circuit_factor_orbits(build_algorithm_m_circuit())
    orbits_ri = set().union(*(_circuit_factor_orbits(build_r_i_circuit(val)) for val in (1, 2, -1)))
    orbits_wak_circ = _circuit_factor_orbits(build_waksman_m2_circuit())

    # Waksman Theorem G.3 factors across nontrivial H in GL_2: (x^T A H e_1 + e_2^T H^-1 B y) etc.
    waksman_orbits: set[str] = set(orbits_wak_circ)
    h_mats = [
        [[1, 0], [0, 1]],
        [[1, 1], [0, 1]],
        [[1, 2], [3, 1]],
    ]
    vecs = [(1, 0), (0, 1), (1, 1), (1, -1), (2, -1)]
    for h in h_mats:
        det = Fraction(h[0][0] * h[1][1] - h[0][1] * h[1][0])
        hi = [[Fraction(h[1][1]) / det, -Fraction(h[0][1]) / det], [-Fraction(h[1][0]) / det, Fraction(h[0][0]) / det]]
        for x in vecs:
            for y in vecs:
                for col_a, row_b in ((0, 1), (1, 0)):
                    c_vec = [
                        Fraction(h[0][col_a]) * x[0], Fraction(h[1][col_a]) * x[0],
                        Fraction(h[0][col_a]) * x[1], Fraction(h[1][col_a]) * x[1],
                        hi[row_b][0] * y[0], hi[row_b][0] * y[1],
                        hi[row_b][1] * y[0], hi[row_b][1] * y[1],
                    ]
                    waksman_orbits.add(_classify_linear_form_8(c_vec))

    allowed = {"orbit1", "orbit2", "orbit3a"}
    all_seen = orbits_strassen | orbits_alg_m | orbits_ri | waksman_orbits
    passed = (
        alg_m_ok and ri_ok and wak_ok and alg_m_f3 and ri_f5 and wak_f3 and wak_f5
        and all_seen.issubset(allowed)
        and all_seen.isdisjoint({"orbit3b", "orbit4", "orbit5"})
    )
    return {
        "alg_m_exact": alg_m_ok and alg_m_f3,
        "r_i_exact": ri_ok and ri_f5,
        "waksman_exact": wak_ok and wak_f3 and wak_f5,
        "strassen_factor_orbits": sorted(orbits_strassen),
        "alg_m_factor_orbits": sorted(orbits_alg_m),
        "r_i_factor_orbits": sorted(orbits_ri),
        "waksman_factor_orbits": sorted(waksman_orbits),
        "forbidden_orbits_absent": all_seen.isdisjoint({"orbit3b", "orbit4", "orbit5"}),
        "passed": passed,
    }


def verify_all_orbit_6gate_circuits() -> dict[str, Any]:
    """Verify exact 6-gate upper bounds for Orbits 1,2,3a, 7-gate UBs for 3b,4,5, and Thm 1.6 audit."""
    expected_gates = {"orbit1": 6, "orbit2": 6, "orbit3a": 6, "orbit3b": 7, "orbit4": 7, "orbit5": 7}
    field_specs = (("Q", None), ("F2", 2), ("F3", 3), ("F5", 5))
    orbit_reports: dict[str, Any] = {}
    all_ok = True
    for ok in ORBIT_KEYS:
        per_field: dict[str, Any] = {}
        for flabel, mp in field_specs:
            circ = build_orbit_upper_bound_circuit(ok, mod_p=mp)
            tgts, _ = m2_orbit_targets(ok, mod_p=mp)
            res = uv.verify_circuit_exact(circ, tgts, mod_p=mp, num_random_checks=10, seed=30 + (mp or 0))
            res["expected_products"] = expected_gates[ok]
            res["c_inf_bounds"] = "6" if expected_gates[ok] == 6 else "[6, 7]"
            res["passed"] = res["exact"] and res["max_abs_error"] == 0 and res["max_eval_error"] == 0 and res["product_count"] == expected_gates[ok]
            all_ok = all_ok and res["passed"]
            per_field[flabel] = res
        orbit_reports[ok] = per_field
    thm16 = audit_theorem_1_6_factor_orbits()
    return {"orbits": orbit_reports, "theorem_1_6_audit": thm16, "passed": all_ok and thm16["passed"]}


# ---------------------------------------------------------------------------
# 3. Exhaustive GL_2(F_q)^3 \rtimes Z_2 6-Orbit Partition Verifier (F_2 & F_3)
# ---------------------------------------------------------------------------

def _orbit_partition_for_prime(q: int) -> dict[str, Any]:
    """Exhaustively compute exact GL_2(F_q)^3 \\rtimes Z_2 orbits on all q^8 - 1 nonzero forms."""
    total = q ** 8 - 1
    pows = tuple(q ** i for i in range(8))

    def encode(s: tuple[int, ...]) -> int:
        return sum(s[i] * pows[i] for i in range(8))

    def rk2(a: int, b: int, c: int, d: int) -> int:
        if (a * d - b * c) % q != 0:
            return 2
        return 0 if (a == 0 and b == 0 and c == 0 and d == 0) else 1

    def invariant_key(s: tuple[int, ...]) -> str:
        u00, u01, u10, u11, v00, v01, v10, v11 = s
        ru, rv = rk2(u00, u01, u10, u11), rk2(v00, v01, v10, v11)
        pair = (min(ru, rv), max(ru, rv))
        if pair == (0, 1):
            return "orbit1"
        if pair == (0, 2):
            return "orbit2"
        if pair == (1, 1):
            vu00 = (v00 * u00 + v01 * u10) % q
            vu01 = (v00 * u01 + v01 * u11) % q
            vu10 = (v10 * u00 + v11 * u10) % q
            vu11 = (v10 * u01 + v11 * u11) % q
            return "orbit3a" if (vu00 == 0 and vu01 == 0 and vu10 == 0 and vu11 == 0) else "orbit3b"
        return "orbit4" if pair == (1, 2) else "orbit5"

    # Generators of GL_2(F_q): swap rows, add row1->row0, and (for q=3) scale row0 by 2
    gl2_gens: list[tuple[tuple[int, int, int, int], tuple[int, int, int, int]]] = [
        ((0, 1, 1, 0), (0, 1, 1, 0)),
        ((1, 1, 0, 1), (1, q - 1, 0, 1)),
    ]
    if q == 3:
        gl2_gens.append(((2, 0, 0, 1), (2, 0, 0, 1)))

    # Precompute all transitions on decoded 8-tuples via fast arithmetic
    def neighbors(idx: int) -> list[int]:
        u00 = idx % q; t = idx // q
        u01 = t % q; t //= q
        u10 = t % q; t //= q
        u11 = t % q; t //= q
        v00 = t % q; t //= q
        v01 = t % q; t //= q
        v10 = t % q; v11 = t // q
        out = [
            v00 + v10 * pows[1] + v01 * pows[2] + v11 * pows[3]
            + u00 * pows[4] + u10 * pows[5] + u01 * pows[6] + u11 * pows[7]
        ]  # swap (V^T, U^T)
        v_tail = v00 * pows[4] + v01 * pows[5] + v10 * pows[6] + v11 * pows[7]
        u_head = u00 + u01 * pows[1] + u10 * pows[2] + u11 * pows[3]
        for (a, b, c, d), (ia, ib, ic, id_) in gl2_gens:
            # (X, I, I): (U*X, V)
            nu00 = (u00 * a + u01 * c) % q; nu01 = (u00 * b + u01 * d) % q
            nu10 = (u10 * a + u11 * c) % q; nu11 = (u10 * b + u11 * d) % q
            out.append(nu00 + nu01 * pows[1] + nu10 * pows[2] + nu11 * pows[3] + v_tail)
            # (I, I, Z): (U, Z*V)
            nv00 = (a * v00 + b * v10) % q; nv01 = (a * v01 + b * v11) % q
            nv10 = (c * v00 + d * v10) % q; nv11 = (c * v01 + d * v11) % q
            out.append(u_head + nv00 * pows[4] + nv01 * pows[5] + nv10 * pows[6] + nv11 * pows[7])
            # (I, Y, I): (Y*U, V*Y^-1)
            yu00 = (a * u00 + b * u10) % q; yu01 = (a * u01 + b * u11) % q
            yu10 = (c * u00 + d * u10) % q; yu11 = (c * u01 + d * u11) % q
            vy00 = (v00 * ia + v01 * ic) % q; vy01 = (v00 * ib + v01 * id_) % q
            vy10 = (v10 * ia + v11 * ic) % q; vy11 = (v10 * ib + v11 * id_) % q
            out.append(yu00 + yu01 * pows[1] + yu10 * pows[2] + yu11 * pows[3] + vy00 * pows[4] + vy01 * pows[5] + vy10 * pows[6] + vy11 * pows[7])
        return out

    def decode(idx: int) -> tuple[int, ...]:
        vals = []
        for _ in range(8):
            vals.append(idx % q)
            idx //= q
        return tuple(vals)

    visited = bytearray(q ** 8)
    orbits_by_inv: dict[str, int] = {}
    orbit_sizes: list[int] = []
    invariant_pure = True

    for start in range(1, q ** 8):
        if visited[start]:
            continue
        visited[start] = 1
        queue = [start]
        inv_tag = invariant_key(decode(start))
        head = 0
        while head < len(queue):
            cur = queue[head]
            head += 1
            for nxt in neighbors(cur):
                if not visited[nxt]:
                    visited[nxt] = 1
                    queue.append(nxt)
                    if invariant_key(decode(nxt)) != inv_tag:
                        invariant_pure = False
        orbit_sizes.append(len(queue))
        orbits_by_inv[inv_tag] = len(queue)

    canon_reps = {
        "orbit1": encode((0, 0, 0, 1, 0, 0, 0, 0)),
        "orbit2": encode((1, 0, 0, 1, 0, 0, 0, 0)),
        "orbit3a": encode((1, 0, 0, 0, 0, 0, 0, 1)),
        "orbit3b": encode((1, 0, 0, 0, 1, 0, 0, 0)),
        "orbit4": encode((1, 0, 0, 1, 1, 0, 0, 0)),
        "orbit5": encode((1, 0, 0, 1, 1, 0, 0, 1)),
    }
    reps_match = all(invariant_key(decode(idx)) == k for k, idx in canon_reps.items())
    return {
        "q": q,
        "total_nonzero": total,
        "num_orbits": len(orbit_sizes),
        "sorted_sizes": tuple(sorted(orbit_sizes)),
        "sizes_by_orbit": orbits_by_inv,
        "invariant_pure": invariant_pure,
        "canonical_reps_match": reps_match,
    }


def verify_gl2_orbit_partition_f2_f3() -> dict[str, Any]:
    f2 = _orbit_partition_for_prime(2)
    f3 = _orbit_partition_for_prime(3)
    f2_ok = (
        f2["num_orbits"] == 6
        and f2["sorted_sizes"] == (12, 18, 27, 36, 54, 108)
        and sum(f2["sorted_sizes"]) == 255
        and f2["invariant_pure"]
        and f2["canonical_reps_match"]
    )
    f3_ok = (
        f3["num_orbits"] == 6
        and f3["sorted_sizes"] == (64, 96, 256, 768, 2304, 3072)
        and sum(f3["sorted_sizes"]) == 6560
        and f3["invariant_pure"]
        and f3["canonical_reps_match"]
    )
    return {"F2": f2, "F3": f3, "passed": f2_ok and f3_ok}


# ---------------------------------------------------------------------------
# 4. Exact Single-Minor Pure-Cube Verifier (2 H(g)) & 4x4 Rank-4 Minors
# ---------------------------------------------------------------------------

def _det_poly_nxn(mat: list[list[Poly]], mod_p: int | None = None) -> Poly:
    n = len(mat)
    if n == 1:
        return uv.poly_norm(mat[0][0], mod_p)
    if n == 2:
        return uv.poly_sub(uv.poly_mul(mat[0][0], mat[1][1], mod_p), uv.poly_mul(mat[0][1], mat[1][0], mod_p), mod_p)
    if n == 3:
        a = uv.poly_mul(mat[0][0], uv.poly_sub(uv.poly_mul(mat[1][1], mat[2][2], mod_p), uv.poly_mul(mat[1][2], mat[2][1], mod_p), mod_p), mod_p)
        b = uv.poly_mul(mat[0][1], uv.poly_sub(uv.poly_mul(mat[1][0], mat[2][2], mod_p), uv.poly_mul(mat[1][2], mat[2][0], mod_p), mod_p), mod_p)
        c = uv.poly_mul(mat[0][2], uv.poly_sub(uv.poly_mul(mat[1][0], mat[2][1], mod_p), uv.poly_mul(mat[1][1], mat[2][0], mod_p), mod_p), mod_p)
        return uv.poly_add(uv.poly_sub(a, b, mod_p), c, mod_p)
    total = uv.poly_zero()
    for col in range(n):
        if not mat[0][col]:
            continue
        sub = [[mat[r][c] for c in range(n) if c != col] for r in range(1, n)]
        term = uv.poly_mul(mat[0][col], _det_poly_nxn(sub, mod_p), mod_p)
        total = uv.poly_add(total, term, mod_p) if col % 2 == 0 else uv.poly_sub(total, term, mod_p)
    return total


def _det_frac_nxn(mat: list[list[Fraction]], mod_p: int | None = None) -> Fraction:
    n = len(mat)
    m = [[uv._norm(x, mod_p) for x in row] for row in mat]
    det = uv._norm(1, mod_p)
    for col in range(n):
        piv = next((r for r in range(col, n) if m[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = uv._norm(-det, mod_p)
        pv = m[col][col]
        det = uv._norm(det * pv, mod_p)
        inv = (Fraction(1) / pv) if mod_p is None else Fraction(pow(int(pv), -1, mod_p))
        for r in range(col + 1, n):
            if m[r][col] != 0:
                fac = uv._norm(m[r][col] * inv, mod_p)
                for c in range(col, n):
                    m[r][c] = uv._norm(m[r][c] - fac * m[col][c], mod_p)
    return det


def _build_2h_lin(orbit_key: str, mod_p: int | None = None) -> list[list[Poly]]:
    polys, _ = m2_orbit_targets(orbit_key, mod_p=mod_p)
    h2 = [[uv.poly_zero() for _ in range(7)] for _ in range(7)]
    for k, p in enumerate(polys):
        gk = uv.poly_var(k, mod_p)
        for m, c in p.items():
            if len(m) == 1:
                ii = m[0][0]
                h2[ii][ii] = uv.poly_add(h2[ii][ii], uv.poly_scale(gk, 2 * c, mod_p), mod_p)
            else:
                ii, jj = m[0][0], m[1][0]
                term = uv.poly_scale(gk, c, mod_p)
                h2[ii][jj] = uv.poly_add(h2[ii][jj], term, mod_p)
                h2[jj][ii] = uv.poly_add(h2[jj][ii], term, mod_p)
    return h2


def verify_single_minor_pure_cubes() -> dict[str, Any]:
    """Verify exact 3x3 single minors of 2H(g) from recon, full 3x3 span ranks, and 4x4 minors."""
    pure_cube_specs: dict[str, tuple[tuple[tuple[int, int, int], tuple[int, int, int], int, int], ...]] = {
        "orbit2": (((0, 1, 3), (0, 3, 5), 0, 1), ((0, 1, 4), (0, 4, 6), 1, 1), ((0, 2, 3), (2, 3, 5), 2, 1), ((0, 2, 4), (2, 4, 6), 3, 1)),
        "orbit3a": (((0, 1, 4), (0, 4, 6), 0, 1), ((2, 3, 4), (2, 4, 6), 2, 1), ((0, 2, 3), (0, 3, 5), 3, 1)),
        "orbit3b": (((0, 1, 5), (0, 1, 5), 0, 2), ((0, 1, 4), (0, 4, 6), 1, 1), ((0, 2, 3), (0, 2, 5), 2, -1), ((2, 3, 4), (2, 4, 6), 3, 1)),
        "orbit4": (((0, 1, 3), (0, 3, 5), 0, 1), ((0, 1, 4), (0, 4, 6), 1, 1), ((0, 2, 3), (0, 2, 5), 2, -1), ((2, 3, 4), (2, 4, 6), 3, 1)),
        "orbit5": (((0, 1, 4), (0, 4, 6), 0, 1), ((0, 1, 3), (0, 1, 5), 1, 1), ((2, 3, 4), (2, 4, 6), 2, 1), ((0, 2, 3), (0, 3, 5), 3, 1)),
    }
    poly_4x4_mons = {
        "orbit2": (((0, 1), (3, 1)), ((0, 1), (4, 1)), ((2, 1), (3, 1)), ((2, 1), (4, 1))),
        "orbit3a": (((0, 1), (4, 1)), ((0, 1), (5, 1)), ((2, 1), (4, 1)), ((2, 1), (5, 1))),
        "orbit3b": (((1, 1), (5, 1)), ((0, 1), (4, 1)), ((3, 1), (5, 1)), ((2, 1), (4, 1))),
        "orbit4": (((1, 1), (5, 1)), ((0, 1), (4, 1)), ((3, 1), (5, 1)), ((2, 1), (4, 1))),
        "orbit5": (((0, 1), (4, 1)), ((0, 1), (5, 1)), ((2, 1), (4, 1)), ((2, 1), (5, 1))),
    }
    hess4_specs = {
        "orbit2": ((0, 0, 1, 0), (0, 2, 3, 5)),
        "orbit3a": ((0, 0, 1, 0), (2, 3, 4, 6)),
        "orbit3b": ((0, 0, 1, 0), (0, 2, 3, 5)),
        "orbit4": ((0, 0, 0, 1), (2, 3, 4, 6)),
        "orbit5": ((1, 0, 0, 0), (0, 1, 4, 6)),
    }
    deg3_mons = [tuple((idx, e) for idx, e in enumerate(exps) if e > 0) for exps in itertools.product(range(4), repeat=4) if sum(exps) == 3]
    triples = list(itertools.combinations(range(7), 3))
    g1_cube = {((1, 3),): Fraction(1)}

    reports: dict[str, Any] = {}
    all_ok = True
    for ok in ("orbit2", "orbit3a", "orbit3b", "orbit4", "orbit5"):
        h2_q = _build_2h_lin(ok, mod_p=None)
        minor_polys_q = [
            d3
            for i, rows in enumerate(triples)
            for cols in triples[i:]
            if (d3 := _det_poly_nxn([[h2_q[r][c] for c in cols] for r in rows]))
        ]
        per_field: dict[str, Any] = {}
        for flabel, mp in (("Q", None), ("F3", 3), ("F5", 5)):
            h2 = h2_q if mp is None else _build_2h_lin(ok, mod_p=mp)
            cubes_ok = True
            for rows, cols, g_idx, coeff in pure_cube_specs[ok]:
                got = _det_poly_nxn([[h2[r][c] for c in cols] for r in rows], mod_p=mp)
                expected = {((g_idx, 3),): uv._norm(coeff, mp)}
                if got != expected:
                    cubes_ok = False
            mats_f = [[uv._norm(mp_q.get(mon, Fraction(0)), mp) for mon in deg3_mons] for mp_q in minor_polys_q]
            rank_3x3 = uv._rref_rank(mats_f, mod_p=mp)
            expected_rank = 19 if ok == "orbit3a" else 20
            g1_missing_ok = True
            if ok == "orbit3a":
                g1_row = [uv._norm(g1_cube.get(mon, Fraction(0)), mp) for mon in deg3_mons]
                g1_missing_ok = uv._rref_rank(mats_f + [g1_row], mod_p=mp) == 20

            polys_f, _ = m2_orbit_targets(ok, mod_p=mp)
            m4_poly = [[p.get(mon, Fraction(0)) for mon in poly_4x4_mons[ok]] for p in polys_f]
            det4_poly = _det_frac_nxn(m4_poly, mod_p=mp)
            g_pt, idx4 = hess4_specs[ok]
            h2_eval = [[uv.poly_eval(h2[r][c], [Fraction(x) for x in g_pt], mod_p=mp) for c in idx4] for r in idx4]
            det4_hess = _det_frac_nxn(h2_eval, mod_p=mp)
            one_m = uv._norm(1, mp)
            neg_m = uv._norm(-1, mp)
            passed = (
                cubes_ok and rank_3x3 == expected_rank and g1_missing_ok
                and det4_poly in (one_m, neg_m) and det4_hess in (one_m, neg_m)
            )
            all_ok = all_ok and passed
            per_field[flabel] = {
                "pure_cubes_exact": cubes_ok,
                "minor3_rank": rank_3x3,
                "g1_cube_only_missing": g1_missing_ok,
                "orbitPolys_4x4_det": str(det4_poly),
                "hess2_4x4_det": str(det4_hess),
                "passed": passed,
            }
        reports[ok] = per_field
    return {"orbits": reports, "passed": all_ok}


# ---------------------------------------------------------------------------
# 5. Strassen 1983 Commutator Witness & Exhaustive F_2 C_2 >= 6 Check
# ---------------------------------------------------------------------------

def _mat_mul_mod(a: list[list[Fraction]], b: list[list[Fraction]], mod_p: int | None) -> list[list[Fraction]]:
    n = len(a)
    return [[uv._norm(sum(a[i][k] * b[k][j] for k in range(n)), mod_p) for j in range(n)] for i in range(n)]


def _mat_inv_4(a: list[list[Fraction]], mod_p: int | None) -> list[list[Fraction]]:
    m = [[uv._norm(a[i][j], mod_p) for j in range(4)] + [uv._norm(1 if i == j else 0, mod_p) for j in range(4)] for i in range(4)]
    for col in range(4):
        piv = next(r for r in range(col, 4) if m[r][col] != 0)
        m[col], m[piv] = m[piv], m[col]
        inv = (Fraction(1) / m[col][col]) if mod_p is None else Fraction(pow(int(m[col][col]), -1, mod_p))
        for j in range(8):
            m[col][j] = uv._norm(m[col][j] * inv, mod_p)
        for r in range(4):
            if r != col and m[r][col] != 0:
                fac = m[r][col]
                for j in range(8):
                    m[r][j] = uv._norm(m[r][j] - fac * m[col][j], mod_p)
    return [row[4:] for row in m]


def _gf2_span_dim(masks: list[int]) -> int:
    basis: dict[int, int] = {}
    for x in masks:
        v = x
        while v:
            msb = v.bit_length() - 1
            piv = basis.get(msb)
            if piv is None:
                basis[msb] = v
                break
            v ^= piv
    return len(basis)


def verify_strassen_commutator_and_f2_c2() -> dict[str, Any]:
    """Verify Strassen 1983 rank-4 commutator (Q,F2,F3,F5) and F_2 8,128 rank-1 C_2 >= 6 bound."""
    s_a_raw = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]]
    s_b_raw = [[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]]
    s_c_raw = [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0]]
    expected_comm_raw = [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

    # Check Orbit 2 multiplication action on vectorized B=(b11,b12,b21,b22)
    o2_polys, _ = m2_orbit_targets("orbit2")
    o2_slice_ok = True
    for a_idx, mat_raw in ((0, s_a_raw), (1, s_b_raw), (2, s_c_raw)):
        for r_c in range(4):
            for c_b in range(4):
                mon = ((a_idx, 1), (3 + c_b, 1))
                if o2_polys[r_c].get(mon, Fraction(0)) != Fraction(mat_raw[r_c][c_b]):
                    o2_slice_ok = False

    comm_results: dict[str, Any] = {}
    comm_all_ok = o2_slice_ok
    for flabel, mp in (("Q", None), ("F2", 2), ("F3", 3), ("F5", 5)):
        sa = [[uv._norm(x, mp) for x in r] for r in s_a_raw]
        sb = [[uv._norm(x, mp) for x in r] for r in s_b_raw]
        sc = [[uv._norm(x, mp) for x in r] for r in s_c_raw]
        sa_inv = _mat_inv_4(sa, mp)
        x_m, y_m = _mat_mul_mod(sb, sa_inv, mp), _mat_mul_mod(sc, sa_inv, mp)
        xy, yx = _mat_mul_mod(x_m, y_m, mp), _mat_mul_mod(y_m, x_m, mp)
        comm = [[uv._norm(xy[i][j] - yx[i][j], mp) for j in range(4)] for i in range(4)]
        exp_c = [[uv._norm(x, mp) for x in r] for r in expected_comm_raw]
        rk_sa = uv._rref_rank(sa, mp)
        rk_comm = uv._rref_rank(comm, mp)
        lb = rk_sa + rk_comm // 2
        ok = (comm == exp_c) and rk_sa == 4 and rk_comm == 4 and lb == 6
        comm_all_ok = comm_all_ok and ok
        comm_results[flabel] = {"rk_Sa": rk_sa, "rk_comm": rk_comm, "bilinear_lb": lb, "passed": ok}

    # Exhaustive F_2 8,128 nonzero rank-1 quadratic forms in 7 vars
    bit_pos = {(i, j): idx for idx, (i, j) in enumerate((i, j) for i in range(7) for j in range(i, 7))}
    lforms = list(range(1, 128))
    rank1_set: set[int] = set()
    for idx_i, l1 in enumerate(lforms):
        for l2 in lforms[idx_i:]:
            mask = 0
            for a in range(7):
                if (l1 >> a) & 1:
                    for b in range(7):
                        if (l2 >> b) & 1:
                            ii, jj = (a, b) if a <= b else (b, a)
                            mask ^= 1 << bit_pos[(ii, jj)]
            rank1_set.add(mask)
    rank1_list = list(rank1_set)

    f2_orbits: dict[str, int] = {}
    expected_max_spans = {"orbit2": 3, "orbit3a": 3, "orbit3b": 2, "orbit4": 3, "orbit5": 2}
    for ok in ("orbit2", "orbit3a", "orbit3b", "orbit4", "orbit5"):
        polys_f2, _ = m2_orbit_targets(ok, mod_p=2)
        w_masks = []
        for p in polys_f2:
            m_int = 0
            for mon in p:
                ii, jj = (mon[0][0], mon[0][0]) if len(mon) == 1 else (mon[0][0], mon[1][0])
                if ii > jj:
                    ii, jj = jj, ii
                m_int |= 1 << bit_pos[(ii, jj)]
            w_masks.append(m_int)
        # Pivot reduction mod W over GF(2)
        pivots: dict[int, int] = {}
        for wm in w_masks:
            v = wm
            while v:
                msb = v.bit_length() - 1
                if msb in pivots:
                    v ^= pivots[msb]
                else:
                    pivots[msb] = v
                    break
        # Back-reduce pivot vectors so projection mod W is canonical
        piv_items = sorted(pivots.items())
        for k_idx, (msb_k, vec_k) in enumerate(piv_items):
            for msb_o, vec_o in piv_items[k_idx + 1:]:
                if (vec_o >> msb_k) & 1:
                    pivots[msb_o] ^= vec_k
        piv_list = sorted(pivots.items(), reverse=True)
        buckets: dict[int, list[int]] = {}
        for rmask in rank1_list:
            rem = rmask
            for msb, pvec in piv_list:
                if (rem >> msb) & 1:
                    rem ^= pvec
            buckets.setdefault(rem, []).append(rmask)
        in_w = buckets.get(0, [])
        max_dim = _gf2_span_dim(in_w)
        for coset, b_masks in buckets.items():
            if coset != 0:
                dim_u = _gf2_span_dim(in_w + b_masks)
                if dim_u > max_dim:
                    max_dim = dim_u
        f2_orbits[ok] = max_dim

    f2_ok = len(rank1_list) == 8128 and f2_orbits == expected_max_spans and all(v < 4 for v in f2_orbits.values())
    return {
        "o2_slices_match": o2_slice_ok,
        "strassen_commutator": comm_results,
        "f2_rank1_count": len(rank1_list),
        "f2_max_rank1_span_in_5D_U": f2_orbits,
        "passed": comm_all_ok and f2_ok,
    }


# ---------------------------------------------------------------------------
# 6. Direct psi-Substitution, Orbit 3a D=3,4,5,6 Obstructions & Adv Lemma E.18
# ---------------------------------------------------------------------------

def _extract_t_coeff(p: Poly, t_idx: int, deg_t: int) -> Poly:
    out: Poly = {}
    for m, c in p.items():
        et = 0
        rem = []
        for v, e in m:
            if v == t_idx:
                et = e
            else:
                rem.append((v, e))
        if et == deg_t:
            out[tuple(rem)] = c
    return out


def _homogeneous_part(p: Poly, deg: int) -> Poly:
    return {m: c for m, c in p.items() if sum(e for _, e in m) == deg}


def _hessian2_rank_poly(q: Poly, n_vars: int = 7, mod_p: int | None = None) -> int:
    mat = [[Fraction(0)] * n_vars for _ in range(n_vars)]
    for m, c in q.items():
        if len(m) == 1 and m[0][1] == 2:
            ii = m[0][0]
            mat[ii][ii] = uv._norm(mat[ii][ii] + 2 * c, mod_p)
        elif len(m) == 2:
            ii, jj = m[0][0], m[1][0]
            mat[ii][jj] = uv._norm(mat[ii][jj] + c, mod_p)
            mat[jj][ii] = uv._norm(mat[jj][ii] + c, mod_p)
    return uv._rref_rank(mat, mod_p=mod_p)


def verify_psi_substitution_and_orbit3a_obstructions() -> dict[str, Any]:
    # (a) Direct psi(z) = t*pi(z) + u*v_1 extracting coeff_{t^{D - m_{G_0}}} over Q, F_3, F_5
    psi_reports: dict[str, Any] = {}
    psi_ok = True
    t_var, u_var = 4, 5
    for flabel, mp in (("Q", None), ("F3", 3), ("F5", 5)):
        z0, z1, z2, z3 = (uv.poly_var(i, mp) for i in range(4))
        t_p, u_p = uv.poly_var(t_var, mp), uv.poly_var(u_var, mp)
        # D=5, m_{G_0}=2 <= D-3=2: G_0={z0}, G_1={z1}, G_2={z2+z3}; pi(z)=(0,z1,z2,z3), v1=(1,0,0,0)
        repl_psi = {0: u_p, 1: uv.poly_mul(t_p, z1, mp), 2: uv.poly_mul(t_p, z2, mp), 3: uv.poly_mul(t_p, z3, mp)}
        def make_p(c0a: int, c0b: int, c1a: int, c1b: int, c2: int) -> Poly:
            facs = [
                uv.poly_add(z0, uv.poly_const(c0a, mp), mp),
                uv.poly_add(z0, uv.poly_const(c0b, mp), mp),
                uv.poly_add(z1, uv.poly_const(c1a, mp), mp),
                uv.poly_add(z1, uv.poly_const(c1b, mp), mp),
                uv.poly_add(uv.poly_add(z2, z3, mp), uv.poly_const(c2, mp), mp),
            ]
            acc = uv.poly_const(1, mp)
            for fc in facs:
                acc = uv.poly_mul(acc, fc, mp)
            return acc

        p_a = make_p(1, 2, 1, -1, 3)
        p_b = make_p(2, 1, -1, 1, 3)
        diff_top = any(uv.poly_sub(_homogeneous_part(p_a, k), _homogeneous_part(p_b, k), mp) for k in (3, 4, 5))
        c_a = _extract_t_coeff(uv.poly_substitute(p_a, repl_psi, mp), t_var, 3)
        c_b = _extract_t_coeff(uv.poly_substitute(p_b, repl_psi, mp), t_var, 3)
        expected_c = uv.poly_mul(
            uv.poly_mul(uv.poly_mul(z1, z1, mp), uv.poly_add(z2, z3, mp), mp),
            uv.poly_mul(uv.poly_add(u_p, uv.poly_const(1, mp), mp), uv.poly_add(u_p, uv.poly_const(2, mp), mp), mp),
            mp,
        )
        # Boundary sharpness at D=4, m_{G_0}=2 > D-3=1: top degs 3,4 match, u^0 term differs
        q1 = uv.poly_mul(uv.poly_mul(uv.poly_add(z0, uv.poly_const(1, mp), mp), uv.poly_add(z0, uv.poly_const(1, mp), mp), mp), uv.poly_mul(z1, z2, mp), mp)
        q2 = uv.poly_mul(uv.poly_mul(z0, uv.poly_add(z0, uv.poly_const(2, mp), mp), mp), uv.poly_mul(z1, z2, mp), mp)
        q_top_match = not any(uv.poly_sub(_homogeneous_part(q1, k), _homogeneous_part(q2, k), mp) for k in (3, 4))
        q_coeff_diff = uv.poly_sub(_extract_t_coeff(uv.poly_substitute(q1, repl_psi, mp), t_var, 2), _extract_t_coeff(uv.poly_substitute(q2, repl_psi, mp), t_var, 2), mp)
        ok_f = (not diff_top) and c_a == expected_c and c_b == expected_c and q_top_match and bool(q_coeff_diff)
        psi_ok = psi_ok and ok_f
        psi_reports[flabel] = {"psi_formula_exact": c_a == expected_c, "coeff_diff_zero": c_a == c_b, "boundary_D4_m2_escapes": q_top_match and bool(q_coeff_diff), "passed": ok_f}

    # (b) Orbit 3a concrete obstructions for D = 3, 4, 5, 6
    # Orbit 3a vars: 0:a11, 1:a12, 2:a21, 3:a22, 4:b11, 5:b12, 6:b21
    v = [uv.poly_var(i) for i in range(7)]
    x, y = v[0], uv.poly_sub(v[5], v[1])
    xy = uv.poly_mul(x, y)
    c21 = uv.poly_add(uv.poly_mul(v[2], v[4]), uv.poly_mul(v[3], v[6]))
    c21_bar = uv.poly_substitute(c21, {0: uv.poly_zero(), 5: v[1]})

    # D = 3: Pi = xy * z1
    z1 = v[2]
    p3_1 = uv.poly_mul(uv.poly_add(uv.poly_add(xy, v[4]), uv.poly_const(1)), uv.poly_add(z1, uv.poly_const(1)))
    p3_2 = uv.poly_mul(uv.poly_add(uv.poly_add(xy, v[6]), uv.poly_const(2)), uv.poly_add(z1, uv.poly_const(-1)))
    d3_top_eq = _homogeneous_part(p3_1, 3) == _homogeneous_part(p3_2, 3)
    diff3_deg2 = uv.poly_sub(_homogeneous_part(p3_1, 2), _homogeneous_part(p3_2, 2))
    d3_kills_z1 = uv.poly_substitute(uv.poly_sub(diff3_deg2, uv.poly_scale(xy, 2)), {2: uv.poly_zero()}) == {}
    d3_c21_rk4 = all(_hessian2_rank_poly(uv.poly_sub(c21, uv.poly_scale(xy, al))) >= 4 for al in (-2, -1, 0, 1, 2))
    d3_ok = d3_top_eq and d3_kills_z1 and d3_c21_rk4

    # D = 4, (2,2), |L|=1 and |L|=0
    s_lin = uv.poly_add(v[2], v[4])
    u_forms = [x, y, uv.poly_add(v[3], v[6]), uv.poly_sub(v[4], v[6]), uv.poly_add(v[2], v[3])]
    s_half = uv.poly_scale(s_lin, Fraction(1, 2))
    l_pairs = [(uv.poly_add(s_half, ui), uv.poly_sub(s_half, ui)) for ui in u_forms]
    p4_list = [uv.poly_mul(uv.poly_add(xy, uv.poly_add(l1, uv.poly_const(k + 1))), uv.poly_add(xy, uv.poly_add(l2, uv.poly_const(k + 2)))) for k, (l1, l2) in enumerate(l_pairs)]
    d4_top_eq = all(_homogeneous_part(p4_list[k], d) == _homogeneous_part(p4_list[0], d) for k in range(1, 5) for d in (3, 4))
    d4_quad_id = all(
        _homogeneous_part(p4_list[k], 2)
        == uv.poly_add(uv.poly_scale(xy, 2 * k + 3), uv.poly_sub(uv.poly_scale(uv.poly_mul(s_lin, s_lin), Fraction(1, 4)), uv.poly_mul(u_forms[k], u_forms[k])))
        for k in range(5)
    )
    # |L|=0: u_0, u_1 in span{x, y} vanish on x=y=0, leaving span{u_2^2, u_3^2, u_4^2} of rank <= 3 < 4
    bar_sq_sum = uv.poly_zero()
    for ui in u_forms:
        ui_bar = uv.poly_substitute(ui, {0: uv.poly_zero(), 5: v[1]})
        bar_sq_sum = uv.poly_add(bar_sq_sum, uv.poly_mul(ui_bar, ui_bar))
    d4_l0_ok = _hessian2_rank_poly(bar_sq_sum) <= 3 and _hessian2_rank_poly(c21_bar) == 4
    d4_ok = d4_top_eq and d4_quad_id and d4_l0_ok

    # D = 5, M_xy = 2, 1-class G_1
    z_g1 = v[4]
    a_fac5 = uv.poly_add(xy, uv.poly_add(v[2], uv.poly_const(1)))
    p5_1 = uv.poly_mul(a_fac5, uv.poly_mul(uv.poly_sub(z_g1, uv.poly_const(2)), uv.poly_mul(uv.poly_sub(z_g1, uv.poly_const(1)), uv.poly_add(z_g1, uv.poly_const(3)))))
    p5_2 = uv.poly_mul(a_fac5, uv.poly_mul(uv.poly_add(z_g1, uv.poly_const(2)), uv.poly_mul(uv.poly_add(z_g1, uv.poly_const(1)), uv.poly_sub(z_g1, uv.poly_const(3)))))
    d5_top_eq = all(_homogeneous_part(p5_1, k) == _homogeneous_part(p5_2, k) for k in (3, 4, 5))
    d5_diff2_only_xy = uv.poly_sub(_homogeneous_part(p5_1, 2), _homogeneous_part(p5_2, 2)) == uv.poly_scale(xy, 12)
    d5_ok = d5_top_eq and d5_diff2_only_xy

    # D = 6, M_other = 0, w=(1,1;2) top-weight
    lbars = [v[2], v[4], v[6]]
    p6_1 = uv.poly_mul(uv.poly_add(xy, uv.poly_add(lbars[0], v[0])), uv.poly_mul(uv.poly_add(xy, uv.poly_add(lbars[1], y)), uv.poly_add(xy, uv.poly_add(lbars[2], uv.poly_const(1)))))
    p6_2 = uv.poly_mul(uv.poly_add(xy, uv.poly_add(lbars[1], uv.poly_scale(v[0], 2))), uv.poly_mul(uv.poly_add(xy, uv.poly_add(lbars[2], uv.poly_scale(y, -1))), uv.poly_add(xy, uv.poly_add(lbars[0], uv.poly_const(3)))))
    # Top-weight w(x)=w(y)=1, w(z')=2 -> wt 6 equals prod(xy + L_bar_r) in deg >= 3
    w6_1 = {m: c for m, c in p6_1.items() if sum(e for _, e in m) >= 3}
    w6_exact = uv.poly_mul(uv.poly_add(xy, lbars[0]), uv.poly_mul(uv.poly_add(xy, lbars[1]), uv.poly_add(xy, lbars[2])))
    # Check weight of every monomial in p6_1 under (a11->1, b12->a12+y, rest->2)
    # Substitute b12 = a12 + y_var (idx 5 -> v1 + v7), weight(v0)=1, weight(v7)=1, weight(v1,v2,v3,v4,v6)=2
    yv = uv.poly_var(7)
    p6_1_w = uv.poly_substitute(p6_1, {5: uv.poly_add(v[1], yv)})
    w6_expected_w = uv.poly_substitute(w6_exact, {5: uv.poly_add(v[1], yv)})
    def mono_wt(m: uv.Monomial) -> int:
        return sum(e * (1 if vr in (0, 7) else 2) for vr, e in m)
    top_wt_1 = {m: c for m, c in p6_1_w.items() if mono_wt(m) == 6}
    max_wt_1 = max((mono_wt(m) for m in p6_1_w), default=0)
    p6_2_w = uv.poly_substitute(p6_2, {5: uv.poly_add(v[1], yv)})
    top_wt_2 = {m: c for m, c in p6_2_w.items() if mono_wt(m) == 6}
    d6_n3_bar_rk = _hessian2_rank_poly(uv.poly_add(uv.poly_mul(lbars[0], lbars[1]), uv.poly_mul(lbars[2], lbars[2]))) <= 3
    d6_ok = (max_wt_1 == 6) and (top_wt_1 == w6_expected_w) and (top_wt_2 == w6_expected_w) and d6_n3_bar_rk and bool(w6_1)

    # (c) Adversarial nested high-fan-in Strassen circuit through Lemma E.18 hyperplane elimination
    strassen_q = build_strassen_m2_exact_circuit()
    m2_tgts_q, _ = m2_full_targets()
    adv_strassen = uv.build_adversarial_nested_circuit(strassen_q, (3,), (0, 1, 2, 4, 5, 6, 7), seed=19)
    adv_exact = uv.verify_circuit_exact(adv_strassen, m2_tgts_q, seed=19)
    elim = uv.eliminate_one_step(adv_strassen, (3,), (0, 1, 2, 4, 5, 6, 7))
    sub_tgts = [uv.poly_substitute(t, {3: elim["sub_poly"]}) for t in m2_tgts_q]
    elim_exact = uv.verify_circuit_exact(elim["circuit"], sub_tgts, seed=20)
    dropped = elim["active_before"] - elim["active_after"]
    adv_ok = (
        adv_exact["exact"] and adv_exact["max_abs_error"] == 0 and adv_strassen.max_fanin >= 4
        and elim["eliminated"] and dropped >= 1 and elim_exact["exact"] and elim_exact["max_abs_error"] == 0
    )

    return {
        "psi_substitution": psi_reports,
        "orbit3a_obstructions": {
            "D3_rank_obstruction": d3_ok,
            "D4_22_L0_L1": d4_ok,
            "D5_Mxy2_1class": d5_ok,
            "D6_Mother0_weighted": d6_ok,
        },
        "adversarial_strassen_e18": {
            "adv_products": adv_strassen.product_count,
            "adv_max_fanin": adv_strassen.max_fanin,
            "active_before": elim["active_before"],
            "active_after": elim["active_after"],
            "dropped": dropped,
            "elim_exact": elim_exact["exact"],
            "passed": adv_ok,
        },
        "passed": psi_ok and d3_ok and d4_ok and d5_ok and d6_ok and adv_ok,
    }


# ---------------------------------------------------------------------------
# 7. Characteristic-2 Branch Lemmas (Lemma 3.2 & Lemma 6.2) & Quotient Check
# ---------------------------------------------------------------------------

def verify_char2_branch_lemmas() -> dict[str, Any]:
    """Verify Lemma 3.2 (Orbit 3b 5-point & exhaustive F_2 check) and
    Lemma 6.2 (characteristic-free D=4,(2,2) hom_2 difference identity + dim-3 quotient check)."""
    # (a) Lemma 3.2: Orbit 3b f_0 = -x_0^2 + x_1*x_5 != l_1 * l_2 over F_2 (all 128x128 pairs)
    o3b_f2, _ = m2_orbit_targets("orbit3b", mod_p=2)
    x0_f2, x1_f2, x5_f2 = uv.poly_var(0, 2), uv.poly_var(1, 2), uv.poly_var(5, 2)
    f0_expected_f2 = uv.poly_add(uv.poly_mul(x0_f2, x0_f2, 2), uv.poly_mul(x1_f2, x5_f2, 2), 2)
    f0_matches_f2 = (o3b_f2[0] == f0_expected_f2)

    five_pt_solutions_f2 = 0
    for u_mask in range(128):
        u0, u1, u5 = (u_mask >> 0) & 1, (u_mask >> 1) & 1, (u_mask >> 5) & 1
        for w_mask in range(128):
            w0, w1, w5 = (w_mask >> 0) & 1, (w_mask >> 1) & 1, (w_mask >> 5) & 1
            if (
                (u0 & w0) == 1
                and (u1 & w1) == 0
                and (u5 & w5) == 0
                and ((u0 & w1) ^ (u1 & w0)) == 0
                and ((u1 & w5) ^ (u5 & w1)) == 1
            ):
                five_pt_solutions_f2 += 1

    eval_pts = (
        [Fraction(1 if i == 0 else 0) for i in range(7)],
        [Fraction(1 if i == 1 else 0) for i in range(7)],
        [Fraction(1 if i == 5 else 0) for i in range(7)],
        [Fraction(1 if i in (0, 1) else 0) for i in range(7)],
        [Fraction(1 if i in (1, 5) else 0) for i in range(7)],
    )
    lemma32_fields: dict[str, bool] = {}
    for flabel, mp in (("Q", None), ("F2", 2), ("F3", 3), ("F5", 5)):
        o3b_tgts, _ = m2_orbit_targets("orbit3b", mod_p=mp)
        vals = [uv.poly_eval(o3b_tgts[0], pt, mod_p=mp) for pt in eval_pts]
        expected_vals = [uv._norm(v, mp) for v in (-1, 0, 0, -1, 1)]
        lemma32_fields[flabel] = (vals == expected_vals)

    lemma32_ok = f0_matches_f2 and (five_pt_solutions_f2 == 0) and all(lemma32_fields.values())

    # (b) Lemma 6.2: Characteristic-free hom_2(P_k - P_t) product identity & quotient dim = 3
    lemma62_fields: dict[str, dict[str, Any]] = {}
    lemma62_ok = True
    for flabel, mp in (("Q", None), ("F2", 2), ("F3", 3), ("F5", 5)):
        vs = [uv.poly_var(i, mp) for i in range(7)]
        x_p, y_p = vs[0], uv.poly_sub(vs[5], vs[1], mp)
        xy_p = uv.poly_mul(x_p, y_p, mp)
        c_val = 1 if mp == 2 else 2
        s_sum = uv.poly_add(vs[2], vs[4], mp)
        l1_list = [
            x_p,
            y_p,
            uv.poly_add(vs[3], vs[6], mp),
            uv.poly_sub(vs[4], vs[6], mp),
            uv.poly_add(vs[2], vs[3], mp),
        ]
        l2_list = [uv.poly_sub(s_sum, l1, mp) for l1 in l1_list]
        d1_list = [uv._norm(k + 1, mp) for k in range(5)]
        d2_list = [uv._norm(2 * k + 1, mp) for k in range(5)]
        pk_list = [
            uv.poly_scale(
                uv.poly_mul(
                    uv.poly_add(uv.poly_add(xy_p, l1_list[k], mp), uv.poly_const(d1_list[k], mp), mp),
                    uv.poly_add(uv.poly_add(xy_p, l2_list[k], mp), uv.poly_const(d2_list[k], mp), mp),
                    mp,
                ),
                c_val,
                mp,
            )
            for k in range(5)
        ]
        t_idx = 0
        deg_ok = True
        hom2_id_ok = True
        for k in range(5):
            diff_p = uv.poly_sub(pk_list[k], pk_list[t_idx], mp)
            if _homogeneous_part(diff_p, 4) or _homogeneous_part(diff_p, 3):
                deg_ok = False
            lhs = _homogeneous_part(diff_p, 2)
            coeff_xy = uv._norm(c_val * (d1_list[k] + d2_list[k] - d1_list[t_idx] - d2_list[t_idx]), mp)
            prod_term = uv.poly_scale(
                uv.poly_mul(
                    uv.poly_sub(l1_list[k], l1_list[t_idx], mp),
                    uv.poly_sub(l2_list[k], l1_list[t_idx], mp),
                    mp,
                ),
                c_val,
                mp,
            )
            rhs = uv.poly_add(uv.poly_scale(xy_p, coeff_xy, mp), prod_term, mp)
            if lhs != rhs:
                hom2_id_ok = False

        o3a_tgts, _ = m2_orbit_targets("orbit3a", mod_p=mp)
        all_monos = sorted({m for p in (o3a_tgts + [xy_p]) for m in p})
        mat_t = [[p.get(m, Fraction(0)) for m in all_monos] for p in o3a_tgts]
        mat_t_xy = mat_t + [[xy_p.get(m, Fraction(0)) for m in all_monos]]
        dim_t = uv._rref_rank(mat_t, mod_p=mp)
        dim_t_plus_xy = uv._rref_rank(mat_t_xy, mod_p=mp)
        quotient_dim = dim_t_plus_xy - 1
        qdim_ok = (dim_t == 4) and (dim_t_plus_xy == 4) and (quotient_dim == 3)
        f_ok = deg_ok and hom2_id_ok and qdim_ok
        lemma62_ok = lemma62_ok and f_ok
        lemma62_fields[flabel] = {
            "deg_diff_le_2": deg_ok,
            "hom2_diff_prod_exact": hom2_id_ok,
            "orbit3a_mod_xy_dim": quotient_dim,
            "passed": f_ok,
        }

    return {
        "lemma32_orbit3b_f0_matches_f2": f0_matches_f2,
        "lemma32_f2_exhaustive_pairs": 128 * 128,
        "lemma32_f2_five_point_solutions": five_pt_solutions_f2,
        "lemma32_five_point_eval_fields": lemma32_fields,
        "lemma32_passed": lemma32_ok,
        "lemma62_fields": lemma62_fields,
        "lemma62_passed": lemma62_ok,
        "passed": lemma32_ok and lemma62_ok,
    }


# ---------------------------------------------------------------------------
# 8. Master Summary Entry Point
# ---------------------------------------------------------------------------

def run_all_m2_verifications() -> dict[str, Any]:
    strassen = verify_strassen_m2_suite()
    orbits_ub = verify_all_orbit_6gate_circuits()
    gl2_orbits = verify_gl2_orbit_partition_f2_f3()
    pure_cubes = verify_single_minor_pure_cubes()
    comm_f2 = verify_strassen_commutator_and_f2_c2()
    psi_o3a = verify_psi_substitution_and_orbit3a_obstructions()
    char2_lemmas = verify_char2_branch_lemmas()
    all_passed = (
        strassen["passed"]
        and orbits_ub["passed"]
        and gl2_orbits["passed"]
        and pure_cubes["passed"]
        and comm_f2["passed"]
        and psi_o3a["passed"]
        and char2_lemmas["passed"]
    )
    return {
        "all_passed": all_passed,
        "strassen_m2": strassen,
        "orbit_upper_bounds": orbits_ub,
        "gl2_orbit_partition": gl2_orbits,
        "single_minor_pure_cubes": pure_cubes,
        "strassen_commutator_and_f2_c2": comm_f2,
        "psi_and_orbit3a_obstructions": psi_o3a,
        "char2_branch_lemmas": char2_lemmas,
    }
