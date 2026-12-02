# Verification log: characteristic-2 extension

Environment: Lean 4.36.0, Mathlib `fc4f59e577fe` (pinned), built from a clean checkout.

## Baseline (original repository, commit a41c134)
- `lake build`: succeeds (6442 jobs).
- `scripts/check_axioms.lean`: every audited declaration depends only on `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `admit`, `native_decide`, or user `axiom`.
- `verify/run_verify.py`: all checks pass.
- `paper/main.tex`: compiles, 18 pages, no overfull boxes, no undefined references.

## Where `(2 : F) ≠ 0` was actually used
Every lemma carrying `h2` was traced. Only two consume it; all others forwarded it.
1. `orbit_no_rank2`, Orbit 3b, coefficient `g 0`: minor `(0,1,5)×(0,1,5) ↦ 2 g₀³`.
2. `orbit3a_d4_22_close` via `d4_m_other_0_22_diff`: the splitting `L = S/2 ± δ`.
(`orbit_linearIndependent`, `orbit_c2_ge_six`, and the E.13 / Orbit 3a chains took `h2` only to pass it to 1 or 2.)

## Changes (split at each use)
- `orbit3b_g0_eq_zero_of_rank2` (paper Lemma 3.2): `g₀(-x₀² + x₁x₅) = ℓ₁ℓ₂ ⇒ g₀ = 0`, every field.
- `orbit_no_rank2`: `by_cases (2 : F) = 0` at the `g 0` step; `h2` hypothesis removed.
- `d4_m_other_0_22_diff_prod` + `orbit3a_d4_22_close_char_two` (paper Lemma 6.2): uses
  `L_{k,1}L_{k,2} − L_{t,1}L_{t,2} = (L_{k,1} − L_{t,1})(L_{k,2} − L_{t,1})` (given equal sums) and `C₂ ≥ 6`.
- `orbit3a_d4_22_close`: `by_cases (2 : F) = 0` at the start; original proof is the `≠ 0` branch.
- `h2` removed from all forwarding lemmas; new `m2_unbounded_fanin_lb`, `m2_unbounded_fanin_exact`,
  `m2_unbounded_fanin_exact_char_two`, `m2_unbounded_fanin_exact_F2`; old `_char_ne_two` / `_char_zero`
  theorems kept as corollaries; `main_theorems_summary` updated.

## After the change (independently re-verified locally)
- `lake build`: succeeds (`6442` jobs; zero new linter warnings in all modified Lean files; unused `E05` binding in `orbit3b_g0_eq_zero_of_rank2` removed and comments aligned to Lemmas `3.2`/`6.2` and Theorem `6.3`).
- `scripts/check_axioms.lean` (`24` declarations, including `orbit3b_g0_eq_zero_of_rank2`, `m2_unbounded_fanin_lb`, `m2_unbounded_fanin_exact`, `m2_unbounded_fanin_exact_char_two`, `m2_unbounded_fanin_exact_F2`, and `main_theorems_summary`): `[propext, Classical.choice, Quot.sound]` only.
- No `sorry` / `admit` / `native_decide` / custom `axiom`.
- `verify/run_verify.py` & `pytest verify/test_m2_unbounded_fanin_verify.py -v`: `14/14 PASS` (pure stdlib, `max_abs_error = 0`), including exhaustive `16,384`-pair `𝔽₂` verification of Lemma 3.2 (`0` solutions) and characteristic-free `hom₂` difference identity + dimension-3 quotient confirmation for Lemma 6.2 across `ℚ, 𝔽₂, 𝔽₃, 𝔽₅`.
- `paper/main.tex` (TinyTeX `pdflatex` 2-pass): compiles cleanly (`19` pages, `0` undefined references, `0` overfull boxes).

## Error found in the paper's prose (Lean proof unaffected)
Theorem 6.2 in the original numbering (6.3 in the revision), subcase D = 4, (v_x, v_y) = (2, 2): the text excluded |K_top| ≤ 4 by claiming that
{f₀,…,f₃} mod F·xy has dimension 4. In Orbit 3a coordinates T₁ = xy, so the dimension is 3 and the
count gives no contradiction. The Lean proof (`orbit3a_d4_22_close`, branch with some r_{k_L} = 0) instead
puts every T_j in the span of xy and four squares δ_k² and applies C₂ ≥ 6. The revised paper uses that
argument.
