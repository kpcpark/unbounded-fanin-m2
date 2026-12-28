# Exact Unbounded Fan-In Arithmetic Complexity $`C_\infty(M_2) = 7`$ over Every Field

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational.svg)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen.svg)](scripts/check_axioms.lean)
[![CI: Verify Lean 4 & Python](https://github.com/kpcpark/unbounded-fanin-m2/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/unbounded-fanin-m2/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![VeriCrate](https://vericrate.pages.dev/badge/unbounded-fanin-m2.svg)](https://vericrate.pages.dev/registry/unbounded-fanin-m2)

**Authors:** Yoon-Jong Lee (Independent Researcher; ORCID: [`0009-0003-8085-8815`](https://orcid.org/0009-0003-8085-8815)) and Yuval Spiizer (Tel Aviv University).

Formally verified in **Lean 4.36.0 + Mathlib4** (`0 sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, `14,651` lines across 7 modules plus root barrel) alongside an exact pure-stdlib Python symbolic companion (`max_abs_error = 0`, `14/14` `pytest` checks) and a standalone 25-page LaTeX manuscript (60 references) resolving the open problem on $2 \times 2$ matrix multiplication $`M_2`$ posed by Yuval Spiizer in [*Partial Homogenization and the Structure of Optimal Algebraic Algorithms*](https://arxiv.org/abs/2611.23622) (`arXiv:2611.23622v1`, Section 3 / Theorem 1.6 / Corollary E.17): proving $`C_\infty(M_2) = 7`$ for arbitrary-depth, unbounded fan-in division-free arithmetic circuits over **every field $F$**, in every characteristic (all characteristic-0 fields $\mathbb{Q}, \mathbb{R}, \mathbb{C}$, every odd-characteristic field, and every characteristic-2 field including $`\mathbb{F}_2`$).

Companion work on division algebras ($`C_\infty(D \oplus \psi) \ge (d+1) + C_\infty(\psi)`$ and $`C_\infty(\mathbb{C}^c) = 3c`$): [`kpcpark/unbounded-fanin-divalg`](https://github.com/kpcpark/unbounded-fanin-divalg) (Concept DOI [`doi:10.5281/zenodo.24604175`](https://doi.org/10.5281/zenodo.24604175)).

---

## 1. Main Mathematical Results

Let $`C_\infty(\phi)`$ denote the minimum number of product gates (of arbitrary unbounded fan-in) in a division-free arithmetic circuit DAG (`Definition A.1` of `arXiv:2611.23622v1`) of arbitrary depth computing $\phi$ as formal polynomials, where scalar constants and $F$-linear combinations are free.

| Result (`paper/main.tex`) | Mathematical Statement | Lean 4 Identifier (`UnboundedFanInM2`) |
| :--- | :--- | :--- |
| **Theorem 1.1** (Every Field) | Over **every field $F$** (any characteristic), $`C_\infty(M_2) = 7`$ (lower bound $\ge 7$ and Strassen upper bound $= 7$). | `m2_unbounded_fanin_exact` (`_char_ne_two` kept as corollary) |
| **Corollary 1.2** ($`\mathrm{char}(F) = 0`$) | Over every characteristic-0 field (`[CharZero F]`), $`C_\infty(M_2) = 7`$. | `m2_unbounded_fanin_exact_char_zero` |
| **Corollary 1.3** ($`\mathrm{char}(F) = 2`$) | Over every field with $(2 : F) = 0$, in particular $`\mathbb{F}_2`$, $`C_\infty(M_2) = 7`$. | `m2_unbounded_fanin_exact_char_two`, `m2_unbounded_fanin_exact_F2` |
| **Theorem 1.4 / Prop. 2.2** (All $F$) | Every $1 \le C.\mathrm{productCount}$ circuit reduces via `Lemma E.18` (`m2Restrict F ℓ`) to **6** $`GL_2(F)^3 \rtimes \mathbb{Z}_2`$ orbits (`orbit1..5`) over every `[Field F]` (including $`\mathbb{F}_2`$). | `lemma_e18_hyperplane_reduction`, `m2_hyperplane_six_orbits` |
| **Lemmas 3.1–3.2 & Theorem 3.3** (All $F$) | Hessian rank-2/4 minor suite, characteristic-2 Orbit 3b branch (`Lemma 3.2`), and $`C_\infty(\text{Orbit 1}) = 6`$ over every `[Field F]`. | `orbit3b_g0_eq_zero_of_rank2`, `orbit_no_rank2`, `orbit_has_hessian_rank4`, `orbit1_unbounded_fanin_lb` |
| **Lemma 4.1 & Theorem 4.2** ($`C_2 \ge 6`$, All $F$) | Quadratic span lower bound $`C_2 \ge 6`$ on Orbits `2, 3a, 3b, 4, 5` over every field via Strassen (1983) commutator projection and pure-`B'` UFD confinement. | `orbit_c2_ge_six`, `strassen_commutator_rank_lb`, `pure_B_ufd_confinement` |
| **Lemma 5.1 & Theorem 5.3** (`Lemma E.13`, All $F$) | Arbitrary-depth `6 ≤ C_∞` on Orbits `2, 3b, 4, 5` over every field via division-free polynomial substitution `psiHom` (`Polynomial.roots`). | `direct_psi_factor_uniqueness`, `lemma_e13_arbitrary_depth`, `orbit_e13_c_infty_ge_six` |
| **Lemma 6.2, Theorem 6.3 & Lemma 6.4** (Orbit 3a, All $F$) | Singular-line partial homogenization (`w(x)=w(y)=1, w(z')=2`, `evalXY0` rank-4 section, and characteristic-2 branch `Lemma 6.2`) gives $`C_\infty(\text{Orbit 3a}) = 6`$ over every field, plus explicit 7-gate Strassen upper bound. | `d4_m_other_0_22_diff_prod` (private), `orbit3a_d4_22_close_char_two` (private), `orbit3a_unbounded_fanin_lb`, `m2_strassen_upper_bound` |

### Why Arbitrary-Depth $`C_\infty(M_2) = 7`$ Required Five Structural Upgrades
1. **Arbitrary-Depth Hyperplane & 6-Orbit Classification:** Formalizes non-redundant gate pruning, `Lemma E.18` ($`C_\infty(M_2) \ge 1 + \min_{\ell \neq 0} C_\infty(M_2|_{\ker\ell})`$), and complete $`GL_2(F)^3 \rtimes \mathbb{Z}_2`$ orbit equivalence over arbitrary fields (including $`\mathbb{F}_2`$).
2. **Characteristic-General `Lemma E.13` without Power Series:** Replaces Spiizer's formal power-series logarithm and Newton identities (dividing by $1,\dots,D-3$, restricted to $`\mathrm{char}(F)=0`$) with polynomial substitution $`\psi(z) = t\pi(z) + u v_1`$ (`psiHom`) and `Polynomial.roots`, extending arbitrary-depth `Lemma E.13` to **every field**.
3. **Uniform $`C_2 \ge 6`$ without Cauchy–Binet:** Combines an idempotent-projection proof of Strassen's 1983 commutator rank bound with UFD zero-kernel support confinement (`pure_B_ufd_confinement`) and explicit $3 \times 3$ pure-cube Hessian minors.
4. **Closing the Singular-Line Obstruction on `Orbit 3a` ($`a_{11} + b_{22} = 0`$):** On Orbit 3a, $`c_{12} = a_{11}(b_{12}-a_{12}) = xy`$ places a nonzero rank-2 bilinear form in the output span, invalidating `Lemma E.13`. Using $3 \times 3$ minors (`orbit3a_unique_rank2_line`) to isolate $xy$ as the unique rank $\le 2$ line, we freeze non-`xy` top factors via `psiHom` and eliminate $xy$-entangled cases across $D \le 2$, $D=3,4$, and $D \ge 5$ via weighted homogeneity ($w(x)=w(y)=1, w(z')=2$) plus the rank-4 section at $x=y=0$.
5. **Characteristic-2 Completion (`Lemmas 3.2` and `6.2`, contributed by Y. Spiizer in v2):** The hypothesis $(2 : F) \neq 0$ enters the proof at only two steps—Orbit 3b's minor $`2\alpha_0^3`$ and Orbit 3a's $D=4, (2,2)$ splitting $`L_{k,i} = \tfrac{1}{2} S_L \pm \delta_k`$. Splitting on $(2 : F) = 0$ at those two points and applying 5-point evaluation (`orbit3b_g0_eq_zero_of_rank2`) and the characteristic-free identity $`(L_{k,1} - L_{t,1})(L_{k,2} - L_{t,1}) = L_{k,1}L_{k,2} - L_{t,1}L_{t,2}`$ (`d4_m_other_0_22_diff_prod`, `orbit3a_d4_22_close_char_two`) extends $`C_\infty(M_2) = 7`$ to every field, including $`\mathbb{F}_2`$.

### Honest Scope Boundaries
- **Characteristic 2 ($`\mathbb{F}_2`$):** **Resolved** for exact formal polynomial circuits (`m2_unbounded_fanin_exact_char_two`, `m2_unbounded_fanin_exact_F2`). This concerns formal polynomial identities; circuits that only agree as functions on $`\mathbb{F}_q^8`$ (where $x^q = x$ may be used) form a different model to which it does not apply.
- **Exactness of Orbits `3b, 4, 5`:** Only $`6 \le C_\infty \le 7`$ (over every field) is proved for the restricted 7-variable maps on Orbits `3b, 4, 5`.
- **Division Gates (`Lemma B.3`) & Approximate Rank:** Results apply strictly to exact division-free `Definition A.1` circuits.

---

## 2. Repository Structure

```text
unbounded-fanin-m2/
├── .github/workflows/
│   └── verify.yml                       # CI: cache get, lake build, check_axioms, sequential leanchecker, pytest
├── lean-toolchain                       # leanprover/lean4:v4.36.0
├── lakefile.toml                        # Lake project targeting UnboundedFanInM2 (pinned mathlib4 v4.36.0)
├── lake-manifest.json                   # Locked transitive commits (mathlib rev fc4f59e577...)
├── UnboundedFanInM2.lean                # Root barrel + main_theorems_summary
├── UnboundedFanInM2/
│   ├── Model.lean                       # Def A.1 DAG <-> CircuitSeq equivalence & FinDivAlg
│   ├── Elimination.lean                 # Topological variable elimination & projection
│   ├── M2Orbits.lean                    # Lemma E.18 reduction & 6-orbit classification (all fields)
│   ├── M2HessianAndOrbit1.lean          # 2H(g) minors, Lemma 3.2 char-2 branch, & Orbit 1 >= 6
│   ├── M2QuadraticRank.lean             # Strassen 1983 commutator, pure-B' UFD, & C_2 >= 6 (all fields)
│   ├── PartialHomogE13.lean             # psiHom polynomial uniqueness & arbitrary-depth Lemma E.13 (all fields)
│   └── M2Orbit3aAndMain.lean            # Orbit 3a (incl. Lemma 6.2 char-2), Strassen UB, & C_infty(M_2)=7 (all fields)
├── scripts/
│   └── check_axioms.lean                # Fail-closed Lean.collectAxioms audit across 24 exported declarations
├── verify/
│   ├── unbounded_fanin_verify.py        # Base pure-stdlib polynomial & ArithCircuit engine
│   ├── m2_unbounded_fanin_verify.py     # Pure-stdlib M_2 / 6-orbit / Orbit 3a / char-2 exact verifier
│   ├── test_m2_unbounded_fanin_verify.py # 14-test pytest suite (AST purity + exact GF(p)/Q checks)
│   └── run_verify.py                    # Zero-dependency CLI verification runner
├── paper/
│   └── main.tex                         # Standalone LaTeX manuscript (arXiv-ready)
├── VERIFICATION.md                      # Characteristic-2 extension verification log
├── LICENSE                              # MIT License
└── CITATION.cff                         # Machine-readable citation metadata
```

Every theorem uses **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders, zero `unsafe` declarations, zero `native_decide`, and zero custom axioms (`14,651` lines total across 7 modules under `UnboundedFanInM2/` plus `UnboundedFanInM2.lean`).

---

## 3. Reproducing the Verification

### Lean 4.36.0 Kernel Check
Install [elan](https://github.com/leanprover/elan), fetch prebuilt Mathlib4 oleans, build the library, run the fail-closed `Lean.collectAxioms` check, and replay all 7 implementation modules sequentially through the toolchain-bundled `leanchecker`:

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
for mod in \
  UnboundedFanInM2.Model \
  UnboundedFanInM2.Elimination \
  UnboundedFanInM2.M2Orbits \
  UnboundedFanInM2.M2HessianAndOrbit1 \
  UnboundedFanInM2.M2QuadraticRank \
  UnboundedFanInM2.PartialHomogE13 \
  UnboundedFanInM2.M2Orbit3aAndMain; do
  lake env leanchecker -v "$mod"
done
```

*(Note: bare `UnboundedFanInM2` is omitted from the `leanchecker` loop because Lean 4.36.0 `leanchecker` expands module prefixes and replays all 8 modules concurrently, which can exhaust 16 GB machines; the 45-line root barrel `UnboundedFanInM2.lean` only packages `main_theorems_summary` from theorems already replayed in the 7 modules above and is checked by `lake build` and `scripts/check_axioms.lean`.)*

The same pipeline (plus the Python verification suite below) is configured in [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

### Exact Symbolic Python Companion (Pure Standard Library)
Requires Python 3.10+ (plus `pytest` for the test suite):

```bash
python verify/run_verify.py
pytest verify/test_m2_unbounded_fanin_verify.py -v
```

What `verify/` checks with exact rational (`Fraction`) and finite-field (`GF(2)`, `GF(3)`, `GF(5)`) arithmetic:
- Exact 0-error Strassen 7-product `ArithCircuit` over $`\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5`$, including exhaustive 256-point verification over $`\mathbb{F}_2`$.
- Explicit exact 6-product circuits on Orbits `1, 2, 3a` and 7-product Strassen restrictions on Orbits `3b, 4, 5`, plus Theorem 1.6 factor-orbit containment (`Strassen`, `Algorithm M`, `R_I`, `Waksman` factors lie exclusively in `{orbit1, orbit2, orbit3a}`).
- Exhaustive $`GL_2(\mathbb{F}_q)^3 \rtimes \mathbb{Z}_2`$ orbit partitioning over $`\mathbb{F}_2`$ (255 non-zero linear forms in 6 orbits) and $`\mathbb{F}_3`$ (6,560 forms in 6 orbits).
- Pure-cube $3 \times 3$ Hessian minor identities (`20/20` on Orbits `2, 3b, 4, 5`; `19/20` on Orbit `3a`), unit $4 \times 4$ minors, Strassen 1983 commutator rank-4 checks, and exhaustive 8,128 rank-1 quadratic form checks confirming $`C_2 \ge 6`$ on $`\mathbb{F}_2`$.
- Characteristic-2 branch checks (`Lemma 3.2` exhaustive 16,384-pair $`\mathbb{F}_2`$ verification with 0 solutions + 5-point evaluations over $`\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5`$; `Lemma 6.2` characteristic-free $`\mathrm{hom}_2`$ difference product identity and Orbit 3a quotient dimension-3 confirmation).
- Direct polynomial `psiHom` substitution witnesses (`Q, F3, F5`) and adversarial Orbit `3a` $D=3,4,5,6$ obstructions plus high-fan-in `Lemma E.18` circuit elimination.

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution and authorship roles across versions:

- **Initial characteristic `≠ 2` version (v1, first author — Yoon-Jong Lee):** The detailed proof discovery and technical constructions for `char(F) ≠ 2` (including the characteristic-general `psiHom` replacement for formal power-series logarithms and the Orbit 3a weighted-homogeneity branches), the initial Lean 4.36.0 + Mathlib4 formalization, the initial companion Python exact symbolic verifier, and the drafting of the v1 manuscript text (`paper/main.tex`) were predominantly generated by AI systems orchestrated and directed by the first author. The first author selected the target open problems from `arXiv:2611.23622v1`, steered the overall orbit classification and characteristic-general proof architecture, audited the formalization of `Definition A.1` and every exported theorem statement against the literature, and enforced scope boundaries and consistency checks across both proof systems.
- **Characteristic-2 extension and expanded literature context (v2, second author — Yuval Spiizer):** Following review of the initial v1 manuscript and formalization, the second author identified that `(2 : F) ≠ 0` was consumed at only two steps, contributed the characteristic-2 branch lemmas (`Lemmas 3.2` and `6.2`) together with their Lean 4 formalizations extending $`C_\infty(M_2) = 7`$ to every field, corrected the dimension-3 quotient prose argument in the $`\lvert K_{\mathrm{top}} \rvert \le 4`$ subcase of `Theorem 6.3`, added the formal-polynomial versus finite-field function clarification in `Remark 8.1`, and drafted the expanded Section 1 introduction, related-work survey, and 60-reference bibliography in `paper/main.tex`. The first author then integrated these contributions, extended the companion Python symbolic verifier with the corresponding characteristic-2 tests, and independently re-verified the full Lean 4 build and manuscript.

**Every mathematical theorem, proposition, lemma, and corollary presented in `paper/main.tex` is independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using strictly `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry` placeholders) and cross-checked by the standalone exact Python symbolic verifier.

---

## 5. Citation

- **Authors:** Yoon-Jong Lee (Independent Researcher; ORCID: `https://orcid.org/0009-0003-8085-8815`) and Yuval Spiizer (Tel Aviv University)
- **Version:** `v2.0.0` (December 2026; extends `v1.1.0` to every field including characteristic 2)
- **Repository:** `https://github.com/kpcpark/unbounded-fanin-m2`
- **Zenodo Concept DOI (all versions):** `https://doi.org/10.5281/zenodo.24625928`
- **Zenodo Version DOI (`v2.0.0`):** `https://doi.org/10.5281/zenodo.25723781` *(prior `v1.1.0` characteristic `≠ 2` archive: `https://doi.org/10.5281/zenodo.24657434`)*
- **Companion Paper (`C_∞(C^c) = 3c` Concept DOI):** `https://doi.org/10.5281/zenodo.24604175`
- **Primary Open-Problem Source:** Yuval Spiizer, *Partial Homogenization and the Structure of Optimal Algebraic Algorithms*, `arXiv:2611.23622v1` (2026).

---

## 6. Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
