# Exact Unbounded Fan-In Arithmetic Complexity $C_\infty(M_2) = 7$ over $\mathrm{char}(F) \neq 2$

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![VeriCrate](https://vericrate.pages.dev/badge/unbounded-fanin-m2.svg)](https://vericrate.pages.dev/registry/unbounded-fanin-m2)

This repository contains the complete **Lean 4.36.0 + Mathlib4 formalization**, **exact zero-error Python symbolic companion**, and **standalone LaTeX manuscript** resolving the open problem on $2 \times 2$ matrix multiplication $M_2$ posed by Yuval Spiizer in [*Partial Homogenization and the Structure of Optimal Algebraic Algorithms*](https://arxiv.org/abs/2611.23622) (`arXiv:2611.23622v1`, Section 3 / Theorem 1.6 / Corollary E.17): proving $C_\infty(M_2) = 7$ for arbitrary-depth, unbounded fan-in division-free arithmetic circuits over **every field $F$ with $(2 : F) \neq 0$** (subsuming all characteristic-0 fields $\mathbb{Q}, \mathbb{R}, \mathbb{C}$ as well as every odd-characteristic field).

Companion work on division algebras ($C_\infty(D \oplus \psi) \ge (d+1) + C_\infty(\psi)$ and $C_\infty(\mathbb{C}^c) = 3c$): [`kpcpark/unbounded-fanin-divalg`](https://github.com/kpcpark/unbounded-fanin-divalg) (Concept DOI [`doi:10.5281/zenodo.24604175`](https://doi.org/10.5281/zenodo.24604175)).

---

## 1. Main Mathematical Results

Let $C_\infty(\phi)$ denote the minimum number of product gates (of arbitrary unbounded fan-in) in a division-free arithmetic circuit DAG (`Definition A.1` of `arXiv:2611.23622v1`) of arbitrary depth computing $\phi$, where scalar constants and $F$-linear combinations are free.

| Result (`paper/main.tex`) | Mathematical Statement | Lean 4 Identifier (`UnboundedFanInM2`) |
| :--- | :--- | :--- |
| **Theorem 1.1** ($\mathrm{char}(F) \neq 2$) | Over **every field $F$ with $(2 : F) \neq 0$**, $C_\infty(M_2) = 7$ (lower bound $\ge 7$ and Strassen upper bound $= 7$). | `m2_unbounded_fanin_exact_char_ne_two` |
| **Corollary 1.2** ($\mathrm{char}(F) = 0$) | Over every characteristic-0 field (`[CharZero F]`), $C_\infty(M_2) = 7$. | `m2_unbounded_fanin_exact_char_zero` |
| **Theorem 1.3 / Prop. 2.2** (All $F$) | Every $1 \le C.\mathrm{productCount}$ circuit reduces via `Lemma E.18` (`m2Restrict F ℓ`) to **6** $GL_2(F)^3 \rtimes \mathbb{Z}_2$ orbits (`orbit1..5`) over every `[Field F]` (including $\mathbb{F}_2$). | `lemma_e18_hyperplane_reduction`, `m2_hyperplane_six_orbits` |
| **Lemma 3.1 & Theorem 3.2** (Orbit 1, all $F$) | Hessian rank-2/4 minor suite over all $F$, and $C_\infty(\text{Orbit 1}) = 6$ over every `[Field F]`. | `orbit_no_rank2`, `orbit_has_hessian_rank4`, `orbit1_unbounded_fanin_lb` |
| **Lemma 4.1 & Theorem 4.2** ($C_2 \ge 6$, $\mathrm{char}\neq 2$) | Quadratic span lower bound $C_2 \ge 6$ on Orbits `2, 3a, 3b, 4, 5` via Strassen (1983) commutator projection and pure-`B'` UFD confinement (`char ≠ 2`). | `orbit_c2_ge_six`, `strassen_commutator_rank_lb`, `pure_B_ufd_confinement` |
| **Lemma 5.1 & Theorem 5.3** (`Lemma E.13`, $\mathrm{char}\neq 2$) | Arbitrary-depth `6 ≤ C_∞` on Orbits `2, 3b, 4, 5` for $(2 : F) \neq 0$, via division-free polynomial substitution `psiHom` (`Polynomial.roots`). | `direct_psi_factor_uniqueness`, `lemma_e13_arbitrary_depth`, `orbit_e13_c_infty_ge_six` |
| **Theorem 6.2 & Lemma 6.3** (Orbit 3a, $\mathrm{char}\neq 2$) | Singular-line partial homogenization (`w(x)=w(y)=1, w(z')=2` + `evalXY0` rank-4 section) gives $C_\infty(\text{Orbit 3a}) = 6$ for $(2 : F) \neq 0$, plus explicit $7$-gate Strassen upper bound over all $F$. | `orbit3a_unbounded_fanin_lb`, `m2_strassen_upper_bound` |

### Why Arbitrary-Depth $C_\infty(M_2) = 7$ Required Four Structural Upgrades
1. **Arbitrary-Depth Hyperplane & 6-Orbit Classification:** Formalizes non-redundant gate pruning, `Lemma E.18` ($`C_\infty(M_2) \ge 1 + \min_{\ell \neq 0} C_\infty(M_2|_{\ker\ell})`$), and complete $GL_2(F)^3 \rtimes \mathbb{Z}_2$ orbit equivalence over arbitrary fields (including $`\mathbb{F}_2`$).
2. **Characteristic-General `Lemma E.13` without Power Series:** Replaces Spiizer's formal power-series logarithm and Newton identities (dividing by $1,\dots,D-3$, restricted to $\mathrm{char}(F)=0$) with polynomial substitution $\psi(z) = t\pi(z) + u v_1$ (`psiHom`) and `Polynomial.roots`, extending arbitrary-depth `Lemma E.13` to **every $(2 : F) \neq 0$ field**.
3. **Uniform $C_2 \ge 6$ without Cauchy–Binet:** Combines an idempotent-projection proof of Strassen's 1983 commutator rank bound with UFD zero-kernel support confinement (`pure_B_ufd_confinement`) and explicit $3 \times 3$ pure-cube Hessian minors.
4. **Closing the Singular-Line Obstruction on `Orbit 3a` ($a_{11} + b_{22} = 0$):** On Orbit 3a, $c_{12} = a_{11}(b_{12}-a_{12}) = xy$ places a nonzero rank-2 bilinear form in the output span, invalidating `Lemma E.13`. Using $3 \times 3$ minors (`orbit3a_unique_rank2_line`) to isolate $xy$ as the unique rank $\le 2$ line, we freeze non-`xy` top factors via `psiHom` and eliminate $xy$-entangled cases across $D \le 2$, $D=3,4$, and $D \ge 5$ via weighted homogeneity ($w(x)=w(y)=1, w(z')=2$) plus the rank-4 section at $x=y=0$.

### Honest Scope Boundaries
- **Characteristic $2$ ($\mathbb{F}_2$):** Lean verifies $C_\infty(M_2) \le 7$ (`m2_strassen_upper_bound`), `lemma_e18_hyperplane_reduction`, `m2_hyperplane_six_orbits`, and `Orbit 1 = 6` (`orbit1_unbounded_fanin_lb`), and Python verifies $6$-gate upper bounds on Orbits `1, 2, 3a` plus $C_2 \ge 6$ via exhaustive $8,128$ rank-1 checks over $`\mathbb{F}_2`$. However, `orbit_no_rank2`, `orbit_c2_ge_six`, `lemma_e13_arbitrary_depth`, and `orbit3a_unbounded_fanin_lb` require $(2 : F) \neq 0$, so $`6 \le C_\infty(M_2)`$ over $`\mathrm{char}(F) = 2`$ remains open.
- **Exactness of Orbits `3b, 4, 5`:** Only $6 \le C_\infty \le 7$ (`(2 : F) ≠ 0`) is proved for the restricted 7-variable maps on Orbits `3b, 4, 5`.
- **Division Gates (`Lemma B.3`) & Approximate Rank:** Results apply strictly to exact division-free `Definition A.1` circuits.

---

## 2. Repository Structure

```text
unbounded-fanin-m2/
├── lean-toolchain                       # leanprover/lean4:v4.36.0
├── lakefile.toml                        # Lake project targeting UnboundedFanInM2 (pinned mathlib4 v4.36.0)
├── lake-manifest.json                   # Locked transitive commits (mathlib rev fc4f59e577...)
├── UnboundedFanInM2.lean                # Root barrel + main_theorems_summary
├── UnboundedFanInM2/
│   ├── Model.lean                       # Def A.1 DAG <-> CircuitSeq equivalence & FinDivAlg
│   ├── Elimination.lean                 # Topological variable elimination & projection
│   ├── M2Orbits.lean                    # Lemma E.18 reduction & 6-orbit classification (all fields)
│   ├── M2HessianAndOrbit1.lean          # 2H(g) pure-cube 3x3 minors, 4x4 minors, & Orbit 1 >= 6
│   ├── M2QuadraticRank.lean             # Strassen 1983 commutator, pure-B' UFD, & C_2 >= 6
│   ├── PartialHomogE13.lean             # psiHom polynomial uniqueness & arbitrary-depth Lemma E.13
│   └── M2Orbit3aAndMain.lean            # Orbit 3a singular-line partial homog, Strassen UB, & C_infty(M_2)=7
├── scripts/
│   └── check_axioms.lean                # #print axioms audit across 19 key exported theorems
├── verify/
│   ├── unbounded_fanin_verify.py        # Base pure-stdlib polynomial & ArithCircuit engine
│   ├── m2_unbounded_fanin_verify.py     # Pure-stdlib M_2 / 6-orbit / Orbit 3a exact verifier
│   ├── test_m2_unbounded_fanin_verify.py # 12-test pytest suite (AST purity + exact GF(p)/Q checks)
│   └── run_verify.py                    # Zero-dependency CLI verification runner
├── paper/
│   └── main.tex                         # Standalone LaTeX manuscript (arXiv-ready)
├── LICENSE                              # MIT License
└── CITATION.cff                         # Machine-readable citation metadata
```

Every theorem uses **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders, zero `native_decide`, and zero custom axioms.

---

## 3. Reproducing the Verification

### Lean 4.36.0 Kernel Check
Install [elan](https://github.com/leanprover/elan), fetch prebuilt Mathlib4 oleans, build the library, and verify axioms:

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```

### Exact Symbolic Python Companion (Pure Standard Library)
Requires Python 3.10+ (plus `pytest` for the test suite):

```bash
python verify/run_verify.py
pytest verify/test_m2_unbounded_fanin_verify.py -v
```

What `verify/` checks with exact rational (`Fraction`) and finite-field (`GF(2)`, `GF(3)`, `GF(5)`) arithmetic:
- Exact $0$-error Strassen $7$-product `ArithCircuit` over $\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$, including exhaustive $256$-point verification over $\mathbb{F}_2$.
- Explicit exact $6$-product circuits on Orbits `1, 2, 3a` and $7$-product Strassen restrictions on Orbits `3b, 4, 5`, plus Theorem 1.6 factor-orbit containment (`Strassen`, `Algorithm M`, `R_I`, `Waksman` factors lie exclusively in `{orbit1, orbit2, orbit3a}`).
- Exhaustive $GL_2(\mathbb{F}_q)^3 \rtimes \mathbb{Z}_2$ orbit partitioning over $\mathbb{F}_2$ ($255$ non-zero linear forms in $6$ orbits) and $\mathbb{F}_3$ ($6,560$ forms in $6$ orbits).
- Pure-cube $3 \times 3$ Hessian minor identities (`20/20` on Orbits `2, 3b, 4, 5`; `19/20` on Orbit `3a`), unit $4 \times 4$ minors, Strassen $1983$ commutator rank-4 checks, and exhaustive $8,128$ rank-1 quadratic form checks confirming $C_2 \ge 6$ on $`\mathbb{F}_2`$.
- Direct polynomial `psiHom` substitution witnesses (`Q, F3, F5`) and adversarial Orbit `3a` $D=3,4,5,6$ obstructions plus high-fan-in `Lemma E.18` circuit elimination.

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: the detailed proof discovery and technical constructions, all subcase analyses (including the characteristic-general `psiHom` replacement for formal logarithms and the Orbit 3a weighted-homogeneity branches), the Lean 4.36.0 + Mathlib4 formalization, the companion Python exact symbolic verifier, and the drafting of the manuscript text (`paper/main.tex`) were predominantly generated by AI systems orchestrated and directed by the author. The human author selected the target open problems from `arXiv:2611.23622v1`, steered the overall orbit classification and characteristic-general proof architecture, audited the formalization of `Definition A.1` and every exported theorem statement against the literature, and enforced scope boundaries (such as keeping `char(F) = 2` open for $M_2$) and consistency checks across both proof systems. **All mathematical claims and theorems presented in `paper/main.tex` are independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) and the standalone exact Python symbolic verifier.

---

## 5. Citation

- **Repository:** `https://github.com/kpcpark/unbounded-fanin-m2`
- **Archival DOI (v1.1.0):** `https://doi.org/10.5281/zenodo.24657434` (Concept DOI, all versions: `https://doi.org/10.5281/zenodo.24625928`)
- **Companion Paper (`C_∞(C^c) = 3c` Concept DOI):** `https://doi.org/10.5281/zenodo.24604175`
- **Primary Open-Problem Source:** Yuval Spiizer, *Partial Homogenization and the Structure of Optimal Algebraic Algorithms*, `arXiv:2611.23622v1` (2026).
