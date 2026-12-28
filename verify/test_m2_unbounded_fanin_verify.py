"""
Standalone deterministic pytest verification & adversarial stress-test suite for
`m2_unbounded_fanin_verify.py` (accompanying `C_infty(M_2) = 7` over every field `F`).
"""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import random
import sys

import pytest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import m2_unbounded_fanin_verify as mv  # noqa: E402
import unbounded_fanin_verify as uv  # noqa: E402

STRICT_ALLOWED_STDLIB = frozenset({
    "__future__",
    "dataclasses",
    "fractions",
    "itertools",
    "math",
    "random",
    "typing",
})
ALLOWED_LOCAL_MODULES = frozenset({"unbounded_fanin_verify"})
BANNED_CALLS = frozenset({"eval", "exec", "compile", "__import__", "open"})


def test_ast_purity_and_line_budget() -> None:
    target = Path(__file__).resolve().parent / "m2_unbounded_fanin_verify.py"
    source = target.read_text(encoding="utf-8")
    lines = source.splitlines()
    assert len(lines) < 1200, f"m2_unbounded_fanin_verify.py has {len(lines)} >= 1200 lines"

    tree = ast.parse(source, filename=str(target))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in (STRICT_ALLOWED_STDLIB | ALLOWED_LOCAL_MODULES), (
                    f"Forbidden import {alias.name}"
                )
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if node.level == 1 and not mod:
                for alias in node.names:
                    assert alias.name in ALLOWED_LOCAL_MODULES, (
                        f"Forbidden relative import {alias.name}"
                    )
            else:
                assert mod in STRICT_ALLOWED_STDLIB, f"Forbidden from-import {mod}"
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in BANNED_CALLS, f"Forbidden call {node.func.id}"


def test_strassen_7gate_m2_over_q_f2_f3_f5() -> None:
    suite = mv.verify_strassen_m2_suite()
    assert suite["passed"] is True
    for flabel in ("Q", "F2", "F3", "F5"):
        res = suite["fields"][flabel]
        assert res["exact"] is True
        assert res["product_count"] == 7
        assert res["max_abs_error"] == Fraction(0)
        assert res["max_eval_error"] == Fraction(0)

    # Exhaustive 256-point evaluation over F_2
    circ_f2 = mv.build_strassen_m2_exact_circuit(mod_p=2)
    tgts_f2, _ = mv.m2_full_targets(mod_p=2)
    for mask in range(256):
        pt = [Fraction((mask >> k) & 1) for k in range(8)]
        assert circ_f2.evaluate_point(pt) == [uv.poly_eval(t, pt, mod_p=2) for t in tgts_f2]


def test_bilinear_trace_strassen_m2_cross_check() -> None:
    def m2_trace_graph(tables: dict[str, dict[tuple[int, int], Fraction]], bond_dim: int) -> Fraction:
        a, b, w = tables["A"], tables["B"], tables["W"]
        total = Fraction(0)
        for i in range(bond_dim):
            for j in range(bond_dim):
                entry = sum(a[(i, k)] * b[(k, j)] for k in range(bond_dim))
                total += w[(i, j)] * entry
        return total

    def strassen_7_pieces(tables: dict[str, dict[tuple[int, int], Fraction]], bond_dim: int) -> list[tuple[Fraction, Fraction]]:
        a, b, w = tables["A"], tables["B"], tables["W"]
        m1 = (a[(0, 0)] + a[(1, 1)]) * (b[(0, 0)] + b[(1, 1)])
        m2 = (a[(1, 0)] + a[(1, 1)]) * b[(0, 0)]
        m3 = a[(0, 0)] * (b[(0, 1)] - b[(1, 1)])
        m4 = a[(1, 1)] * (b[(1, 0)] - b[(0, 0)])
        m5 = (a[(0, 0)] + a[(0, 1)]) * b[(1, 1)]
        m6 = (a[(1, 0)] - a[(0, 0)]) * (b[(0, 0)] + b[(0, 1)])
        m7 = (a[(0, 1)] - a[(1, 1)]) * (b[(1, 0)] + b[(1, 1)])
        w00, w01, w10, w11 = w[(0, 0)], w[(0, 1)], w[(1, 0)], w[(1, 1)]
        return [
            (w00 + w11, m1),
            (w10 - w11, m2),
            (w01 + w11, m3),
            (w00 + w10, m4),
            (-w00 + w01, m5),
            (w11, m6),
            (w00, m7),
        ]

    rng = random.Random(7)
    max_err = Fraction(0)
    for _ in range(10):
        tables = {
            name: {(i, j): Fraction(rng.randint(-7, 7), rng.randint(1, 5)) for i in range(2) for j in range(2)}
            for name in ("A", "B", "W")
        }
        lhs = m2_trace_graph(tables, 2)
        rhs = sum(coef * val for coef, val in strassen_7_pieces(tables, 2))
        err = abs(lhs - rhs)
        if err > max_err:
            max_err = err
    assert max_err == Fraction(0)


def test_orbit_6gate_and_7gate_upper_bounds_and_thm16_audit() -> None:
    res = mv.verify_all_orbit_6gate_circuits()
    assert res["passed"] is True
    for ok in ("orbit1", "orbit2", "orbit3a"):
        for flabel in ("Q", "F2", "F3", "F5"):
            info = res["orbits"][ok][flabel]
            assert info["exact"] is True and info["product_count"] == 6 and info["max_abs_error"] == Fraction(0)
    for ok in ("orbit3b", "orbit4", "orbit5"):
        for flabel in ("Q", "F2", "F3", "F5"):
            info = res["orbits"][ok][flabel]
            assert info["exact"] is True and info["product_count"] == 7 and info["max_abs_error"] == Fraction(0)

    with pytest.raises(ValueError):
        mv.build_orbit_6gate_circuit("orbit3b")

    thm16 = res["theorem_1_6_audit"]
    assert thm16["alg_m_exact"] is True
    assert thm16["r_i_exact"] is True
    assert thm16["waksman_exact"] is True
    assert thm16["forbidden_orbits_absent"] is True
    assert thm16["strassen_factor_orbits"] == ["orbit1", "orbit2"]
    assert thm16["alg_m_factor_orbits"] == ["orbit1", "orbit3a"]
    assert thm16["r_i_factor_orbits"] == ["orbit1", "orbit3a"]
    assert thm16["waksman_factor_orbits"] == ["orbit3a"]


def test_gl2_orbit_partition_f2_and_f3_exhaustive() -> None:
    part = mv.verify_gl2_orbit_partition_f2_f3()
    assert part["passed"] is True
    f2, f3 = part["F2"], part["F3"]
    assert f2["num_orbits"] == 6 and f2["sorted_sizes"] == (12, 18, 27, 36, 54, 108)
    assert f2["sizes_by_orbit"] == {"orbit2": 12, "orbit1": 18, "orbit3a": 27, "orbit5": 36, "orbit3b": 54, "orbit4": 108}
    assert f3["num_orbits"] == 6 and f3["sorted_sizes"] == (64, 96, 256, 768, 2304, 3072)
    assert f3["sizes_by_orbit"] == {"orbit1": 64, "orbit2": 96, "orbit3a": 256, "orbit3b": 768, "orbit5": 2304, "orbit4": 3072}


def test_single_minor_pure_cubes_2h_g_over_q_f3_f5() -> None:
    cubes = mv.verify_single_minor_pure_cubes()
    assert cubes["passed"] is True
    for ok in ("orbit2", "orbit3b", "orbit4", "orbit5"):
        for flabel in ("Q", "F3", "F5"):
            info = cubes["orbits"][ok][flabel]
            assert info["pure_cubes_exact"] is True
            assert info["minor3_rank"] == 20
    for flabel in ("Q", "F3", "F5"):
        info3a = cubes["orbits"]["orbit3a"][flabel]
        assert info3a["pure_cubes_exact"] is True
        assert info3a["minor3_rank"] == 19
        assert info3a["g1_cube_only_missing"] is True


def test_explicit_4x4_minors_on_orbit_polys_and_hessian() -> None:
    cubes = mv.verify_single_minor_pure_cubes()
    unit_strs = {"Q": {"1", "-1"}, "F3": {"1", "2"}, "F5": {"1", "4"}}
    for ok in ("orbit2", "orbit3a", "orbit3b", "orbit4", "orbit5"):
        for flabel, valid_det in unit_strs.items():
            info = cubes["orbits"][ok][flabel]
            assert info["orbitPolys_4x4_det"] in valid_det
            assert info["hess2_4x4_det"] in valid_det
            assert info["passed"] is True


def test_strassen_1983_commutator_rank4_and_orbit2_slices() -> None:
    res = mv.verify_strassen_commutator_and_f2_c2()
    assert res["o2_slices_match"] is True
    for flabel in ("Q", "F2", "F3", "F5"):
        cm = res["strassen_commutator"][flabel]
        assert cm["passed"] is True
        assert cm["rk_Sa"] == 4 and cm["rk_comm"] == 4 and cm["bilinear_lb"] == 6


def test_f2_exhaustive_8128_rank1_c2_ge_6() -> None:
    res = mv.verify_strassen_commutator_and_f2_c2()
    assert res["passed"] is True
    assert res["f2_rank1_count"] == 8128
    assert res["f2_max_rank1_span_in_5D_U"] == {
        "orbit2": 3,
        "orbit3a": 3,
        "orbit3b": 2,
        "orbit4": 3,
        "orbit5": 2,
    }
    assert all(span_dim < 4 for span_dim in res["f2_max_rank1_span_in_5D_U"].values())


def test_direct_psi_substitution_q_f3_f5() -> None:
    res = mv.verify_psi_substitution_and_orbit3a_obstructions()
    for flabel in ("Q", "F3", "F5"):
        psi = res["psi_substitution"][flabel]
        assert psi["psi_formula_exact"] is True
        assert psi["coeff_diff_zero"] is True
        assert psi["boundary_D4_m2_escapes"] is True
        assert psi["passed"] is True


def test_orbit3a_d3_d4_d5_d6_obstructions_and_adversarial_e18() -> None:
    res = mv.verify_psi_substitution_and_orbit3a_obstructions()
    assert res["passed"] is True
    obs = res["orbit3a_obstructions"]
    assert obs["D3_rank_obstruction"] is True
    assert obs["D4_22_L0_L1"] is True
    assert obs["D5_Mxy2_1class"] is True
    assert obs["D6_Mother0_weighted"] is True
    adv = res["adversarial_strassen_e18"]
    assert adv["passed"] is True
    assert adv["adv_max_fanin"] >= 4
    assert adv["dropped"] >= 1
    assert adv["elim_exact"] is True


def test_char2_lemma_3_2_orbit3b_exhaustive_f2_and_five_point_obstruction() -> None:
    res = mv.verify_char2_branch_lemmas()
    assert res["lemma32_passed"] is True
    assert res["lemma32_orbit3b_f0_matches_f2"] is True
    assert res["lemma32_f2_exhaustive_pairs"] == 16384
    assert res["lemma32_f2_five_point_solutions"] == 0
    assert res["lemma32_five_point_eval_fields"] == {
        "Q": True,
        "F2": True,
        "F3": True,
        "F5": True,
    }


def test_char2_lemma_6_2_orbit3a_d4_22_diff_prod_and_quotient_dim3() -> None:
    res = mv.verify_char2_branch_lemmas()
    assert res["lemma62_passed"] is True
    for flabel in ("Q", "F2", "F3", "F5"):
        info = res["lemma62_fields"][flabel]
        assert info["deg_diff_le_2"] is True
        assert info["hom2_diff_prod_exact"] is True
        assert info["orbit3a_mod_xy_dim"] == 3
        assert info["passed"] is True


def test_run_all_m2_verifications_master() -> None:
    res = mv.run_all_m2_verifications()
    assert res["all_passed"] is True
    assert res["strassen_m2"]["passed"] is True
    assert res["orbit_upper_bounds"]["passed"] is True
    assert res["gl2_orbit_partition"]["passed"] is True
    assert res["single_minor_pure_cubes"]["passed"] is True
    assert res["strassen_commutator_and_f2_c2"]["passed"] is True
    assert res["psi_and_orbit3a_obstructions"]["passed"] is True
    assert res["char2_branch_lemmas"]["passed"] is True
