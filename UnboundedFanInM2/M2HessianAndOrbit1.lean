import UnboundedFanInM2.M2Orbits
import UnboundedFanInM2.Elimination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Module 4: Symmetric Hessian Pure-Cube Minors & `Orbit 1` Elimination (`C_∞(Orbit 1) = 6`)

Accompanying `arXiv:2611.23622v1` (*Partial Homogenization and the Structure of Optimal Algebraic Algorithms*,
Yuval Spiizer, 2026) and `verify/m2_unbounded_fanin_verify.py`:
1. Symmetric scaled Hessian `hessian2 q` over any `[CommRing F]` (`det3_rank2_eq_zero`: all 3×3 minors vanish on `ℓ_1 ℓ_2`).
2. Explicit pure-cube 3×3 minor witnesses:
   - `orbit_no_rank2` (Orbits `2, 3b, 4, 5` over every field; char-2 branch `orbit3b_g0_eq_zero_of_rank2`): no nonzero rank-≤2 quadratic form in target span.
   - `orbit3a_unique_rank2_line` (over EVERY `[Field F]`): `F · c_12` is the unique rank-≤2 line in Orbit 3a's span.
3. `orbit_has_hessian_rank4` (over EVERY `[Field F]`): unit-determinant 4×4 minor on Orbits `2, 3a, 3b, 4, 5`.
4. `orbit1_unbounded_fanin_lb` (over EVERY `[Field F]`, incl. `𝔽_2`): `6 ≤ C.productCount` on Orbit 1 (`a_22 = 0`).
-/

open scoped BigOperators

namespace UnboundedFanInM2

/-! ## Section 1: Explicit Orbit Polynomials, `hessian2`, and Rank-≤2 Vanishing Minors -/

section Hessian2AndRank2

/-- Explicit quadratic polynomials in 7 variables (`Fin 7`) for each of the 6 `M_2` hyperplane
    orbits (`c11, c12, c21, c22` indexed by `Fin 4`). -/
noncomputable def orbitFun (F : Type*) [CommRing F] (orb : M2Orbit) (k : Fin 4) :
    MvPolynomial (Fin 7) F :=
  let x : Fin 7 → MvPolynomial (Fin 7) F := MvPolynomial.X
  match orb, k with
  | .orbit1, 0 => x 0 * x 3 + x 1 * x 5
  | .orbit1, 1 => x 0 * x 4 + x 1 * x 6
  | .orbit1, 2 => x 2 * x 3
  | .orbit1, 3 => x 2 * x 4
  | .orbit2, 0 => x 0 * x 3 + x 1 * x 5
  | .orbit2, 1 => x 0 * x 4 + x 1 * x 6
  | .orbit2, 2 => x 2 * x 3 - x 0 * x 5
  | .orbit2, 3 => x 2 * x 4 - x 0 * x 6
  | .orbit3a, 0 => x 0 * x 4 + x 1 * x 6
  | .orbit3a, 1 => x 0 * x 5 - x 1 * x 0
  | .orbit3a, 2 => x 2 * x 4 + x 3 * x 6
  | .orbit3a, 3 => x 2 * x 5 - x 3 * x 0
  | .orbit3b, 0 => -(x 0 * x 0) + x 1 * x 5
  | .orbit3b, 1 => x 0 * x 4 + x 1 * x 6
  | .orbit3b, 2 => -(x 2 * x 0) + x 3 * x 5
  | .orbit3b, 3 => x 2 * x 4 + x 3 * x 6
  | .orbit4, 0 => -(x 0 * x 0) - x 0 * x 3 + x 1 * x 5
  | .orbit4, 1 => x 0 * x 4 + x 1 * x 6
  | .orbit4, 2 => -(x 2 * x 0) - x 2 * x 3 + x 3 * x 5
  | .orbit4, 3 => x 2 * x 4 + x 3 * x 6
  | .orbit5, 0 => x 0 * x 4 + x 1 * x 6
  | .orbit5, 1 => x 0 * x 5 - x 1 * x 0 - x 1 * x 3 - x 1 * x 4
  | .orbit5, 2 => x 2 * x 4 + x 3 * x 6
  | .orbit5, 3 => x 2 * x 5 - x 3 * x 0 - x 3 * x 3 - x 3 * x 4

/-- `orbitPolys F orb` agrees term-by-term with `orbitFun F orb`. -/
lemma orbitPolys_eq_orbitFun (F : Type*) [CommRing F] (orb : M2Orbit) :
    orbitPolys F orb =
      [orbitFun F orb 0, orbitFun F orb 1, orbitFun F orb 2, orbitFun F orb 3] := by
  cases orb
  all_goals
    simp only [orbitPolys, orbitFun, m2Polys, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dropSubstHom, dropIdx] <;> ring

/-- Twice the symmetric Hessian matrix `(2H(q))_{ij}` extracted directly from polynomial coefficients
    (`2 * coeff(2 e_i)` on the diagonal, `coeff(e_i + e_j)` off the diagonal). -/
noncomputable def hessian2 {F : Type*} [CommRing F] {n : ℕ} (q : MvPolynomial (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  fun i j =>
    if i = j then 2 * q.coeff (Finsupp.single i 2)
    else q.coeff (Finsupp.single i 1 + Finsupp.single j 1)

@[simp]
lemma hessian2_zero {F : Type*} [CommRing F] {n : ℕ} :
    hessian2 (0 : MvPolynomial (Fin n) F) = 0 := by
  ext i j
  dsimp [hessian2]
  split_ifs <;> simp

@[simp]
lemma hessian2_add {F : Type*} [CommRing F] {n : ℕ} (p q : MvPolynomial (Fin n) F) :
    hessian2 (p + q) = hessian2 p + hessian2 q := by
  ext i j
  dsimp [hessian2]
  split_ifs
  · simp [mul_add]
  · simp

@[simp]
lemma hessian2_neg {F : Type*} [CommRing F] {n : ℕ} (p : MvPolynomial (Fin n) F) :
    hessian2 (-p) = -hessian2 p := by
  ext i j
  dsimp [hessian2]
  split_ifs <;> simp [mul_neg]

@[simp]
lemma hessian2_sub {F : Type*} [CommRing F] {n : ℕ} (p q : MvPolynomial (Fin n) F) :
    hessian2 (p - q) = hessian2 p - hessian2 q := by
  rw [sub_eq_add_neg, hessian2_add, hessian2_neg, ← sub_eq_add_neg]

@[simp]
lemma hessian2_smul {F : Type*} [CommRing F] {n : ℕ} (c : F) (p : MvPolynomial (Fin n) F) :
    hessian2 (c • p) = c • hessian2 p := by
  ext i j
  simp only [hessian2, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring
  · rw [MvPolynomial.coeff_smul, smul_eq_mul]

@[simp]
lemma hessian2_C_mul {F : Type*} [CommRing F] {n : ℕ} (c : F) (p : MvPolynomial (Fin n) F) :
    hessian2 (MvPolynomial.C c * p) = c • hessian2 p := by
  ext i j
  dsimp [hessian2]
  split_ifs
  · simp [MvPolynomial.coeff_C_mul]; ring
  · simp [MvPolynomial.coeff_C_mul]

lemma hessian2_sum {F : Type*} [CommRing F] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) F) :
    hessian2 (∑ k ∈ s, f k) = ∑ k ∈ s, hessian2 (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, hessian2_add, ih, Finset.sum_insert ha]

private lemma single_add_single_eq_single_two {n : ℕ} (a b i : Fin n) :
    Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 2 ↔ a = i ∧ b = i := by
  constructor
  · intro h
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    have hai : a = i := by
      by_contra hne
      simp [Finsupp.single_apply, hne] at ha
    have hbi : b = i := by
      by_contra hne
      simp [Finsupp.single_apply, hne] at hb
    exact ⟨hai, hbi⟩
  · rintro ⟨rfl, rfl⟩
    ext k
    simp [Finsupp.single_apply]
    split_ifs <;> omega

private lemma single_add_single_eq_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : Fin n) :
    Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · intro h
    have hne_ab : a ≠ b := by
      rintro rfl
      have ha := DFunLike.congr_fun h a
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at ha
      by_cases hai : a = i
      · subst hai; simp [hij] at ha
      · by_cases haj : a = j
        · subst haj; simp [hij.symm] at ha
        · simp [hai, haj] at ha
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    have ha_mem : a = i ∨ a = j := by
      by_contra hnone
      push Not at hnone
      simp [hne_ab, hnone.1, hnone.2] at ha
    have hb_mem : b = i ∨ b = j := by
      by_contra hnone
      push Not at hnone
      simp [hne_ab.symm, hnone.1, hnone.2] at hb
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact False.elim (hne_ab rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hne_ab rfl)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

lemma hessian2_X_mul_X {F : Type*} [CommRing F] {n : ℕ} (a b i j : Fin n) :
    hessian2 (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) F) i j =
      (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0) := by
  have hmul : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [← pow_one (MvPolynomial.X a : MvPolynomial (Fin n) F),
      ← pow_one (MvPolynomial.X b : MvPolynomial (Fin n) F),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  dsimp [hessian2]
  rw [hmul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, MvPolynomial.coeff_monomial]
    by_cases hab : a = i ∧ b = i
    · have heq := (single_add_single_eq_single_two a b i).mpr hab
      rcases hab with ⟨rfl, rfl⟩
      simp [heq]; ring
    · have hne : Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single i 2 :=
        fun h => hab ((single_add_single_eq_single_two a b i).mp h)
      simp [hne, hab]
  · rw [ite_eq_right hij, MvPolynomial.coeff_monomial]
    by_cases hpair : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · have heq := (single_add_single_eq_pair hij a b).mpr hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hij, Ne.symm hij]
      · simp [heq, hij, Ne.symm hij]
    · have hne : Finsupp.single a 1 + Finsupp.single b 1 ≠
          Finsupp.single i 1 + Finsupp.single j 1 :=
        fun h => hpair ((single_add_single_eq_pair hij a b).mp h)
      have h1 : ¬(a = i ∧ b = j) := fun h => hpair (Or.inl h)
      have h2 : ¬(a = j ∧ b = i) := fun h => hpair (Or.inr h)
      simp [hne, h1, h2]

lemma hessian2_mul_lin {F : Type*} [CommRing F] {n : ℕ}
    {ℓ₁ ℓ₂ : MvPolynomial (Fin n) F} (h₁ : ℓ₁.IsHomogeneous 1) (h₂ : ℓ₂.IsHomogeneous 1) :
    ∀ i j : Fin n,
      hessian2 (ℓ₁ * ℓ₂) i j =
        ℓ₁.coeff (Finsupp.single i 1) * ℓ₂.coeff (Finsupp.single j 1) +
        ℓ₁.coeff (Finsupp.single j 1) * ℓ₂.coeff (Finsupp.single i 1) := by
  have hdeg1 : ℓ₁.totalDegree ≤ 1 := h₁.totalDegree_le
  have hdeg2 : ℓ₂.totalDegree ≤ 1 := h₂.totalDegree_le
  have hc1 : ℓ₁.coeff 0 = 0 := h₁.coeff_eq_zero (d := 0) (by simp)
  have hc2 : ℓ₂.coeff 0 = 0 := h₂.coeff_eq_zero (d := 0) (by simp)
  have heq1 : ℓ₁ = ∑ a : Fin n, MvPolynomial.C (ℓ₁.coeff (Finsupp.single a 1)) * MvPolynomial.X a := by
    have hs := eq_C_add_sum_X_of_totalDegree_le_one hdeg1
    rw [hc1, map_zero, zero_add] at hs
    exact hs
  have heq2 : ℓ₂ = ∑ b : Fin n, MvPolynomial.C (ℓ₂.coeff (Finsupp.single b 1)) * MvPolynomial.X b := by
    have hs := eq_C_add_sum_X_of_totalDegree_le_one hdeg2
    rw [hc2, map_zero, zero_add] at hs
    exact hs
  intro i j
  let c₁ := fun a : Fin n => ℓ₁.coeff (Finsupp.single a 1)
  let c₂ := fun b : Fin n => ℓ₂.coeff (Finsupp.single b 1)
  have hprod : ℓ₁ * ℓ₂ = ∑ a : Fin n, ∑ b : Fin n,
      MvPolynomial.C (c₁ a * c₂ b) * (MvPolynomial.X a * MvPolynomial.X b) := by
    nth_rw 1 [heq1, heq2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  rw [hprod, hessian2_sum]
  simp only [Matrix.sum_apply, hessian2_sum, hessian2_C_mul, Matrix.smul_apply, smul_eq_mul,
    hessian2_X_mul_X, mul_add]
  simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  have hsum_pair : ∀ (u v : Fin n) (f : Fin n → Fin n → F),
      (∑ x : Fin n, ∑ y : Fin n, (if x = u ∧ y = v then f x y else 0)) = f u v := by
    intro u v f
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro y _ hy; simp [hy]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hsum_pair i j (fun a b => c₁ a * c₂ b), hsum_pair j i (fun a b => c₁ a * c₂ b)]

/-- Every `3 × 3` minor of `hessian2 (ℓ₁ * ℓ₂)` vanishes over ANY commutative ring `F`
    whenever `ℓ₁, ℓ₂` are homogeneous of degree `1` (`2H(ℓ₁ ℓ₂) = a bᵀ + b aᵀ` has rank `≤ 2`). -/
theorem det3_rank2_eq_zero :
    ∀ (F : Type*) [CommRing F] (n : ℕ) (ℓ₁ ℓ₂ : MvPolynomial (Fin n) F),
      ℓ₁.IsHomogeneous 1 → ℓ₂.IsHomogeneous 1 →
      ∀ (r c : Fin 3 → Fin n), ((hessian2 (ℓ₁ * ℓ₂)).submatrix r c).det = 0 := by
  intro F _ n ℓ₁ ℓ₂ h₁ h₂ r c
  have hmul := hessian2_mul_lin h₁ h₂
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, hmul]
  ring

end Hessian2AndRank2

/-! ## Section 2: Single-Minor Pure-Cube Witnesses & Unique Orbit 3a Rank-2 Line -/

section PureCubeMinors

private lemma eval_orbit_hessian_eq {F : Type*} [CommRing F] (orb : M2Orbit) (g : Fin 4 → F) :
    hessian2 (∑ k : Fin 4, g k • orbitFun F orb k) =
      ∑ k : Fin 4, g k • hessian2 (orbitFun F orb k) := by
  rw [hessian2_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hessian2_smul]

private lemma det_fin_three_of {F : Type*} [CommRing F]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : F) :
    (!![a00, a01, a02; a10, a11, a12; a20, a21, a22] : Matrix (Fin 3) (Fin 3) F).det =
      a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 +
      a01 * a12 * a20 + a02 * a10 * a21 - a02 * a11 * a20 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, ← Fin.succ_one_eq_two, ← Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]

private lemma cube_eq_zero {F : Type*} [CommRing F] [NoZeroDivisors F] {x : F} (h : x ^ 3 = 0) :
    x = 0 := by
  have hmul : x * (x * x) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hmul with rfl | h2
  · rfl
  · rcases mul_eq_zero.mp h2 with rfl | rfl <;> rfl

private lemma orbit2_minor_det {F : Type*} [CommRing F] (g : Fin 4 → F) :
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit2 k)).submatrix ![0, 1, 3] ![0, 3, 5]).det = g 0 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit2 k)).submatrix ![0, 1, 4] ![0, 4, 6]).det = g 1 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit2 k)).submatrix ![0, 2, 3] ![2, 3, 5]).det = g 2 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit2 k)).submatrix ![0, 2, 4] ![2, 4, 6]).det = g 3 ^ 3 := by
  rw [eval_orbit_hessian_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit2 k)).submatrix ![0, 1, 3] ![0, 3, 5] =
        !![0, g 0, -g 2; 0, 0, g 0; g 0, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit2 k)).submatrix ![0, 1, 4] ![0, 4, 6] =
        !![0, g 1, -g 3; 0, 0, g 1; g 1, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit2 k)).submatrix ![0, 2, 3] ![2, 3, 5] =
        !![0, g 0, -g 2; 0, g 2, 0; g 2, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit2 k)).submatrix ![0, 2, 4] ![2, 4, 6] =
        !![0, g 1, -g 3; 0, g 3, 0; g 3, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring

private lemma orbit3a_minor_det {F : Type*} [CommRing F] (g : Fin 4 → F) :
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit3a k)).submatrix ![0, 1, 4] ![0, 4, 6]).det = g 0 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit3a k)).submatrix ![2, 3, 4] ![2, 4, 6]).det = g 2 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit3a k)).submatrix ![0, 2, 3] ![0, 3, 5]).det = g 3 ^ 3 := by
  rw [eval_orbit_hessian_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit3a k)).submatrix ![0, 1, 4] ![0, 4, 6] =
        !![0, g 0, 0; -g 1, 0, g 0; g 0, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit3a k)).submatrix ![2, 3, 4] ![2, 4, 6] =
        !![0, g 2, 0; 0, 0, g 2; g 2, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit3a k)).submatrix ![0, 2, 3] ![0, 3, 5] =
        !![0, -g 3, g 1; 0, 0, g 3; -g 3, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring

private lemma orbit3b_minor_det {F : Type*} [CommRing F] (g : Fin 4 → F) :
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit3b k)).submatrix ![0, 1, 5] ![0, 1, 5]).det = 2 * g 0 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit3b k)).submatrix ![0, 1, 4] ![0, 4, 6]).det = g 1 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit3b k)).submatrix ![0, 2, 3] ![0, 2, 5]).det = -(g 2 ^ 3) ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit3b k)).submatrix ![2, 3, 4] ![2, 4, 6]).det = g 3 ^ 3 := by
  rw [eval_orbit_hessian_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit3b k)).submatrix ![0, 1, 5] ![0, 1, 5] =
        !![-(2 * g 0), 0, 0; 0, 0, g 0; 0, g 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        first
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; done)
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; ring)
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit3b k)).submatrix ![0, 1, 4] ![0, 4, 6] =
        !![-(2 * g 0), g 1, 0; 0, 0, g 1; g 1, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        first
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; done)
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; ring)
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit3b k)).submatrix ![0, 2, 3] ![0, 2, 5] =
        !![-(2 * g 0), -g 2, 0; -g 2, 0, 0; 0, 0, g 2] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        first
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; done)
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; ring)
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit3b k)).submatrix ![2, 3, 4] ![2, 4, 6] =
        !![0, g 3, 0; 0, 0, g 3; g 3, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring

private lemma orbit4_minor_det {F : Type*} [CommRing F] (g : Fin 4 → F) :
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit4 k)).submatrix ![0, 1, 3] ![0, 3, 5]).det = g 0 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit4 k)).submatrix ![0, 1, 4] ![0, 4, 6]).det = g 1 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit4 k)).submatrix ![0, 2, 3] ![0, 2, 5]).det = -(g 2 ^ 3) ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit4 k)).submatrix ![2, 3, 4] ![2, 4, 6]).det = g 3 ^ 3 := by
  rw [eval_orbit_hessian_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit4 k)).submatrix ![0, 1, 3] ![0, 3, 5] =
        !![-(2 * g 0), -g 0, 0; 0, 0, g 0; -g 0, 0, g 2] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        first
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; done)
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; ring)
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit4 k)).submatrix ![0, 1, 4] ![0, 4, 6] =
        !![-(2 * g 0), g 1, 0; 0, 0, g 1; g 1, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        first
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; done)
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; ring)
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit4 k)).submatrix ![0, 2, 3] ![0, 2, 5] =
        !![-(2 * g 0), -g 2, 0; -g 2, 0, 0; -g 0, -g 2, g 2] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        first
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; done)
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; ring)
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit4 k)).submatrix ![2, 3, 4] ![2, 4, 6] =
        !![0, g 3, 0; -g 2, 0, g 3; g 3, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring

private lemma orbit5_minor_det {F : Type*} [CommRing F] (g : Fin 4 → F) :
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit5 k)).submatrix ![0, 1, 4] ![0, 4, 6]).det = g 0 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit5 k)).submatrix ![0, 1, 3] ![0, 1, 5]).det = g 1 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit5 k)).submatrix ![2, 3, 4] ![2, 4, 6]).det = g 2 ^ 3 ∧
    ((hessian2 (∑ k : Fin 4, g k • orbitFun F .orbit5 k)).submatrix ![0, 2, 3] ![0, 3, 5]).det = g 3 ^ 3 := by
  rw [eval_orbit_hessian_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit5 k)).submatrix ![0, 1, 4] ![0, 4, 6] =
        !![0, g 0, 0; -g 1, -g 1, g 0; g 0, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit5 k)).submatrix ![0, 1, 3] ![0, 1, 5] =
        !![0, -g 1, g 1; -g 1, 0, 0; -g 3, -g 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit5 k)).submatrix ![2, 3, 4] ![2, 4, 6] =
        !![0, g 2, 0; 0, -g 3, g 2; g 2, 0, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_fin_three_of]; ring
  · have hM : (∑ k : Fin 4, g k • hessian2 (orbitFun F .orbit5 k)).submatrix ![0, 2, 3] ![0, 3, 5] =
        !![0, -g 3, g 1; 0, 0, g 3; -g 3, -(2 * g 3), 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        first
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; done)
        | (simp [orbitFun, Fin.sum_univ_four, hessian2_X_mul_X, Fin.reduceEq]; ring)
    rw [hM, det_fin_three_of]; ring

/-- **Characteristic-2 branch of `orbit_no_rank2` on Orbit 3b** (Lemma 3.2 in the paper; the
    argument is valid in every characteristic). If `g 1 = g 2 = g 3 = 0` and
    `g 0 • (-(x₀²) + x₁x₅)` is a product of two homogeneous linear forms, then `g 0 = 0`.
    Proof: compare `ℓ₁ ℓ₂` with `g₀(-x₀² + x₁x₅)` at `e₀, e₁, e₅, e₀+e₁, e₁+e₅`. -/
lemma orbit3b_g0_eq_zero_of_rank2 (F : Type*) [Field F] (g : Fin 4 → F)
    (ℓ₁ ℓ₂ : MvPolynomial (Fin 7) F) (h₁ : ℓ₁.IsHomogeneous 1) (h₂ : ℓ₂.IsHomogeneous 1)
    (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (heq : (∑ k : Fin 4, g k • orbitFun F .orbit3b k) = ℓ₁ * ℓ₂) : g 0 = 0 := by
  classical
  have hlin : ∀ ℓ : MvPolynomial (Fin 7) F, ℓ.IsHomogeneous 1 → ∀ v : Fin 7 → F,
      MvPolynomial.eval v ℓ = ∑ a : Fin 7, ℓ.coeff (Finsupp.single a 1) * v a := by
    intro ℓ hℓ v
    have h0 : ℓ.coeff 0 = 0 := hℓ.coeff_eq_zero (by simp)
    conv_lhs => rw [eq_C_add_sum_X_of_totalDegree_le_one hℓ.totalDegree_le]
    simp [h0, map_sum]
  set u : Fin 7 → F := fun a => ℓ₁.coeff (Finsupp.single a 1) with hu
  set w : Fin 7 → F := fun a => ℓ₂.coeff (Finsupp.single a 1) with hw
  have hev : ∀ v : Fin 7 → F, g 0 * (-(v 0 * v 0) + v 1 * v 5) =
      (∑ a, u a * v a) * (∑ a, w a * v a) := by
    intro v
    have h := congrArg (MvPolynomial.eval v) heq
    rw [map_mul, hlin ℓ₁ h₁, hlin ℓ₂ h₂] at h
    simp only [Fin.sum_univ_four, orbitFun, hg1, hg2, hg3, zero_smul, add_zero, MvPolynomial.smul_eval,
      map_add, map_mul, map_neg, MvPolynomial.eval_X] at h
    simp only [hu, hw]
    linear_combination h
  have E0 := hev ![1, 0, 0, 0, 0, 0, 0]
  have E1 := hev ![0, 1, 0, 0, 0, 0, 0]
  have E5 := hev ![0, 0, 0, 0, 0, 1, 0]
  have E01 := hev ![1, 1, 0, 0, 0, 0, 0]
  have E15 := hev ![0, 1, 0, 0, 0, 1, 0]
  simp [Fin.sum_univ_seven] at E0 E1 E5 E01 E15
  -- E0 : -g0 = u0 w0, E1 : 0 = u1 w1, E5 : 0 = u5 w5, ...
  have P1 : u 1 * w 1 = 0 := by rcases E1 with h | h <;> simp [h]
  have P5 : u 5 * w 5 = 0 := by rcases E5 with h | h <;> simp [h]
  have A01 : u 0 * w 1 + u 1 * w 0 = 0 := by linear_combination E0 - E01 - P1
  have A15 : u 1 * w 5 + u 5 * w 1 = g 0 := by linear_combination -E15 - P1 - P5
  by_contra hg0
  rcases mul_eq_zero.mp P5 with hu5 | hw5
  · have hu1 : u 1 ≠ 0 := fun h => hg0 (by rw [← A15, h, hu5]; ring)
    have hw1 : w 1 = 0 := (mul_eq_zero.mp P1).resolve_left hu1
    have hw0 : w 0 = 0 := (mul_eq_zero.mp (by linear_combination A01 - u 0 * hw1 :
      u 1 * w 0 = 0)).resolve_left hu1
    exact hg0 (by linear_combination -E0 - u 0 * hw0)
  · have hw1 : w 1 ≠ 0 := fun h => hg0 (by rw [← A15, h, hw5]; ring)
    have hu1 : u 1 = 0 := (mul_eq_zero.mp P1).resolve_right hw1
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination A01 - w 0 * hu1 :
      u 0 * w 1 = 0)).resolve_right hw1
    exact hg0 (by linear_combination -E0 - w 0 * hu0)

/-- For Orbits `2, 3b, 4, 5` over EVERY field `F` (any characteristic), no nonzero `F`-linear
    combination of the four quadratic targets has product rank `≤ 2` (`ℓ₁ * ℓ₂`).
    The proof splits only at the Orbit 3b coefficient `g 0`: for `(2 : F) ≠ 0` it uses the
    pure-cube minor `2 g₀³`; for `(2 : F) = 0` it uses `orbit3b_g0_eq_zero_of_rank2`. -/
theorem orbit_no_rank2 :
    ∀ (F : Type*) [Field F],
      ∀ orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
        ∀ (g : Fin 4 → F) (ℓ₁ ℓ₂ : MvPolynomial (Fin 7) F),
          ℓ₁.IsHomogeneous 1 → ℓ₂.IsHomogeneous 1 →
          (∑ k : Fin 4, g k • orbitFun F orb k) = ℓ₁ * ℓ₂ → g = 0 := by
  intro F _ orb horb g ℓ₁ ℓ₂ h₁ h₂ heq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with rfl | rfl | rfl | rfl
  · obtain ⟨m0, m1, m2, m3⟩ := orbit2_minor_det (F := F) g
    have d0 : g 0 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 3] ![0, 3, 5]
      rwa [← heq, m0] at h
    have d1 : g 1 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 4] ![0, 4, 6]
      rwa [← heq, m1] at h
    have d2 : g 2 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 2, 3] ![2, 3, 5]
      rwa [← heq, m2] at h
    have d3 : g 3 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 2, 4] ![2, 4, 6]
      rwa [← heq, m3] at h
    ext k; fin_cases k <;> exact cube_eq_zero (by assumption)
  · obtain ⟨m0, m1, m2, m3⟩ := orbit3b_minor_det (F := F) g
    have d1 : g 1 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 4] ![0, 4, 6]
      rwa [← heq, m1] at h
    have d2 : g 2 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 2, 3] ![0, 2, 5]
      rw [← heq, m2, neg_eq_zero] at h
      exact h
    have d3 : g 3 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![2, 3, 4] ![2, 4, 6]
      rwa [← heq, m3] at h
    -- Split point (paper, proof of Lemma 3.1(2)): the only use of `(2 : F) ≠ 0`.
    have d0 : g 0 = 0 := by
      by_cases h2 : (2 : F) = 0
      · -- characteristic 2: Lemma 3.2
        exact orbit3b_g0_eq_zero_of_rank2 F g ℓ₁ ℓ₂ h₁ h₂
          (cube_eq_zero d1) (cube_eq_zero d2) (cube_eq_zero d3) heq
      · -- characteristic ≠ 2: the pure-cube minor `(0,1,5) × (0,1,5) ↦ 2 g₀³`
        have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 5] ![0, 1, 5]
        rw [← heq, m0] at h
        exact cube_eq_zero ((mul_eq_zero.mp h).resolve_left h2)
    ext k; fin_cases k
    · exact d0
    all_goals exact cube_eq_zero (by assumption)
  · obtain ⟨m0, m1, m2, m3⟩ := orbit4_minor_det (F := F) g
    have d0 : g 0 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 3] ![0, 3, 5]
      rwa [← heq, m0] at h
    have d1 : g 1 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 4] ![0, 4, 6]
      rwa [← heq, m1] at h
    have d2 : g 2 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 2, 3] ![0, 2, 5]
      rw [← heq, m2, neg_eq_zero] at h
      exact h
    have d3 : g 3 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![2, 3, 4] ![2, 4, 6]
      rwa [← heq, m3] at h
    ext k; fin_cases k <;> exact cube_eq_zero (by assumption)
  · obtain ⟨m0, m1, m2, m3⟩ := orbit5_minor_det (F := F) g
    have d0 : g 0 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 4] ![0, 4, 6]
      rwa [← heq, m0] at h
    have d1 : g 1 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 3] ![0, 1, 5]
      rwa [← heq, m1] at h
    have d2 : g 2 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![2, 3, 4] ![2, 4, 6]
      rwa [← heq, m2] at h
    have d3 : g 3 ^ 3 = 0 := by
      have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 2, 3] ![0, 3, 5]
      rwa [← heq, m3] at h
    ext k; fin_cases k <;> exact cube_eq_zero (by assumption)

/-- On Orbit 3a over EVERY field `F` (including `Char 2`), the unique rank-≤2 line in the span
    of `orbitPolys F .orbit3a` is `F · c12` (`g 0 = 0 ∧ g 2 = 0 ∧ g 3 = 0`). -/
theorem orbit3a_unique_rank2_line :
    ∀ (F : Type*) [Field F] (g : Fin 4 → F) (ℓ₁ ℓ₂ : MvPolynomial (Fin 7) F),
      ℓ₁.IsHomogeneous 1 → ℓ₂.IsHomogeneous 1 →
      (∑ k : Fin 4, g k • orbitFun F .orbit3a k) = ℓ₁ * ℓ₂ →
      g 0 = 0 ∧ g 2 = 0 ∧ g 3 = 0 := by
  intro F _ g ℓ₁ ℓ₂ h₁ h₂ heq
  obtain ⟨m0, m2, m3⟩ := orbit3a_minor_det (F := F) g
  have d0 : g 0 ^ 3 = 0 := by
    have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 1, 4] ![0, 4, 6]
    rwa [← heq, m0] at h
  have d2 : g 2 ^ 3 = 0 := by
    have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![2, 3, 4] ![2, 4, 6]
    rwa [← heq, m2] at h
  have d3 : g 3 ^ 3 = 0 := by
    have h := det3_rank2_eq_zero F 7 ℓ₁ ℓ₂ h₁ h₂ ![0, 2, 3] ![0, 3, 5]
    rwa [← heq, m3] at h
  exact ⟨cube_eq_zero d0, cube_eq_zero d2, cube_eq_zero d3⟩

end PureCubeMinors

/-! ## Section 3: Explicit Rank-4 Forms Across All Five Non-Trivial Orbits -/

section Rank4Forms

private lemma det_swap2_swap2 {F : Type*} [CommRing F] :
    (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) F).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ_zero_eq_one, Matrix.det_fin_three, Fin.succAbove]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]

private lemma orbitFun_mem_orbitPolys {F : Type*} [CommRing F] (orb : M2Orbit) (k : Fin 4) :
    orbitFun F orb k ∈ orbitPolys F orb := by
  rw [orbitPolys_eq_orbitFun]
  fin_cases k <;> simp

/-- Every non-trivial orbit `orb ∈ {orbit2, orbit3a, orbit3b, orbit4, orbit5}` over EVERY field `F`
    has an explicit quadratic target in `orbitPolys F orb` whose Hessian `hessian2` has a `4 × 4`
    minor equal to `1 ≠ 0` (hence rank `≥ 4`). -/
theorem orbit_has_hessian_rank4 :
    ∀ (F : Type*) [Field F],
      ∀ orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
        ∃ p ∈ orbitPolys F orb, ∃ r c : Fin 4 → Fin 7,
          ((hessian2 p).submatrix r c).det ≠ 0 := by
  intro F _ orb horb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with rfl | rfl | rfl | rfl | rfl
  · refine ⟨orbitFun F .orbit2 0, orbitFun_mem_orbitPolys .orbit2 0, ![0, 3, 1, 5], ![0, 3, 1, 5], ?_⟩
    have hM : (hessian2 (orbitFun F .orbit2 0)).submatrix ![0, 3, 1, 5] ![0, 3, 1, 5] =
        !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_swap2_swap2]
    exact one_ne_zero
  · refine ⟨orbitFun F .orbit3a 0, orbitFun_mem_orbitPolys .orbit3a 0, ![0, 4, 1, 6], ![0, 4, 1, 6], ?_⟩
    have hM : (hessian2 (orbitFun F .orbit3a 0)).submatrix ![0, 4, 1, 6] ![0, 4, 1, 6] =
        !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_swap2_swap2]
    exact one_ne_zero
  · refine ⟨orbitFun F .orbit3b 1, orbitFun_mem_orbitPolys .orbit3b 1, ![0, 4, 1, 6], ![0, 4, 1, 6], ?_⟩
    have hM : (hessian2 (orbitFun F .orbit3b 1)).submatrix ![0, 4, 1, 6] ![0, 4, 1, 6] =
        !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_swap2_swap2]
    exact one_ne_zero
  · refine ⟨orbitFun F .orbit4 1, orbitFun_mem_orbitPolys .orbit4 1, ![0, 4, 1, 6], ![0, 4, 1, 6], ?_⟩
    have hM : (hessian2 (orbitFun F .orbit4 1)).submatrix ![0, 4, 1, 6] ![0, 4, 1, 6] =
        !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_swap2_swap2]
    exact one_ne_zero
  · refine ⟨orbitFun F .orbit5 0, orbitFun_mem_orbitPolys .orbit5 0, ![0, 4, 1, 6], ![0, 4, 1, 6], ?_⟩
    have hM : (hessian2 (orbitFun F .orbit5 0)).submatrix ![0, 4, 1, 6] ![0, 4, 1, 6] =
        !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [orbitFun, hessian2_X_mul_X, Fin.reduceEq]
    rw [hM, det_swap2_swap2]
    exact one_ne_zero

end Rank4Forms

/-! ## Section 4: Orbit 1 (`a22 = 0`) Unbounded Fan-In Lower Bound (`≥ 6`) -/

section Orbit1LowerBound

/-- Variable partition of Orbit 1 (`Fin 7`) into `X₁ = Fin 2` (`b21, b22`) and
    `X₂ = Fin 5` (`a11, a12, a21, b11, b12`). -/
def orbit1VarEquiv : Fin 7 ≃ (Fin 2 ⊕ Fin 5) where
  toFun i := match i.val with
    | 0 => Sum.inr 0
    | 1 => Sum.inr 1
    | 2 => Sum.inr 2
    | 3 => Sum.inr 3
    | 4 => Sum.inr 4
    | 5 => Sum.inl 0
    | _ => Sum.inl 1
  invFun v := match v with
    | Sum.inl 0 => 5
    | Sum.inl 1 => 6
    | Sum.inr 0 => 0
    | Sum.inr 1 => 1
    | Sum.inr 2 => 2
    | Sum.inr 3 => 3
    | Sum.inr 4 => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by
    rcases v with x | y
    · fin_cases x <;> rfl
    · fin_cases y <;> rfl

/-- Orbit 1 target polynomials re-indexed into `Fin 2 ⊕ Fin 5`. -/
noncomputable def orbit1Target (F : Type*) [CommRing F] :
    List (MvPolynomial (Fin 2 ⊕ Fin 5) F) :=
  let x := fun v : Fin 2 ⊕ Fin 5 => MvPolynomial.X (R := F) v
  [ x (Sum.inr 0) * x (Sum.inr 3) + x (Sum.inr 1) * x (Sum.inl 0),
    x (Sum.inr 0) * x (Sum.inr 4) + x (Sum.inr 1) * x (Sum.inl 1),
    x (Sum.inr 2) * x (Sum.inr 3),
    x (Sum.inr 2) * x (Sum.inr 4) ]

private lemma orbitPolys_orbit1_rename (F : Type*) [CommRing F] :
    (orbitPolys F .orbit1).map (MvPolynomial.rename orbit1VarEquiv) = orbit1Target F := by
  simp [orbitPolys_eq_orbitFun, orbitFun, orbit1Target, orbit1VarEquiv]

private lemma totalDegree_monomial_two_add {V : Type*} (u v : V) :
    (Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ).sum (fun _ k => k) = 2 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

private lemma coeff_deg2_mem_affineActive_zero {F X₁ X₂ : Type*} [Field F]
    (E : Finset X₁) (A : Set (MvPolynomial (X₁ ⊕ X₂) F))
    (m : (X₁ ⊕ X₂) →₀ ℕ) (hm_deg : m.sum (fun _ k => k) = 2)
    (x : X₁) (hx_m : Sum.inl x ∈ m.support)
    (hA : ∀ q ∈ A, Sum.inl x ∉ q.vars) :
    ∀ p ∈ Submodule.span F (affineActive F E X₂ ∪ A), p.coeff m = 0 := by
  classical
  intro p hp
  have hgen : ∀ g ∈ affineActive F E X₂ ∪ A, g.coeff m = 0 := by
    intro g hg
    rcases hg with (rfl | ⟨v, _, rfl⟩) | hq
    · refine MvPolynomial.coeff_C_of_ne_zero ?_ 1
      intro h0
      simp [h0] at hm_deg
    · have hne : Finsupp.single v 1 ≠ m := by
        intro heq
        have hsum : (Finsupp.single v 1 : (X₁ ⊕ X₂) →₀ ℕ).sum (fun _ k => k) =
            m.sum (fun _ k => k) := congrArg (fun f => f.sum (fun _ k => k)) heq
        simp [hm_deg] at hsum
      rw [MvPolynomial.coeff_X, ite_eq_right hne]
    · by_contra hne
      have hm_supp : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
      exact hA g hq ((MvPolynomial.mem_vars_iff_mem_support (Sum.inl x)).mpr ⟨m, hm_supp, hx_m⟩)
  change p ∈ LinearMap.ker (MvPolynomial.lcoeff F m)
  refine Submodule.span_le.mpr ?_ hp
  intro g hg
  exact hgen g hg

private lemma mem_support_single_add_single {V : Type*} (u v : V) :
    u ∈ (Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ).support := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
  omega

private lemma coeff_X_mul_X_pair_fin4 {F : Type*} [CommRing F]
    (a b a' b' : Fin 4) (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1)
    (hb : b = 2 ∨ b = 3) (hb' : b' = 2 ∨ b' = 3) :
    (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 4) F).coeff
      (Finsupp.single a' 1 + Finsupp.single b' 1) = if a = a' ∧ b = b' then 1 else 0 := by
  have hmul : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 4) F) =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [← pow_one (MvPolynomial.X a : MvPolynomial (Fin 4) F),
      ← pow_one (MvPolynomial.X b : MvPolynomial (Fin 4) F),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmul, MvPolynomial.coeff_monomial]
  have heq_iff : Finsupp.single a 1 + Finsupp.single b 1 =
      Finsupp.single a' 1 + Finsupp.single b' 1 ↔ a = a' ∧ b = b' := by
    have hab : a ≠ b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hab' : a' ≠ b' := by rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide
    have hpair := single_add_single_eq_pair hab' a b
    have hno : ¬(a = b' ∧ b = a') := by
      rintro ⟨rfl, rfl⟩
      rcases ha with h | h <;> rcases hb' with h' | h' <;> simp [h] at h'
    simpa [hno] using hpair
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [heq_iff, h]

private lemma card_span_ge_of_linearIndependent {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k m : ℕ} (T : Fin k → V) (Q : Fin m → V)
    (hli : LinearIndependent F T) (hT : ∀ i, T i ∈ Submodule.span F (Set.range Q)) :
    k ≤ m := by
  classical
  have hs_eq : (Finset.univ.image Q : Set V) = Set.range Q := by simp
  have h_lt : Module.rank F (Submodule.span F (Set.range Q)) < Cardinal.aleph0 := by
    rw [← hs_eq]
    exact rank_span_of_finset (Finset.univ.image Q)
  have h1 : Module.finrank F (Submodule.span F (Set.range T)) = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : Module.finrank F (Submodule.span F (Set.range T)) ≤
      Module.finrank F (Submodule.span F (Set.range Q)) :=
    Cardinal.toNat_le_toNat
      (Submodule.rank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hT))) h_lt
  have h3 : Module.finrank F (Submodule.span F (Set.range Q)) ≤ m := by
    rw [← hs_eq]
    exact (finrank_span_finset_le_card (R := F) _).trans
      (Finset.card_image_le.trans (by simp))
  omega

private noncomputable def orbit1Pi (F : Type*) [CommRing F] :
    MvPolynomial (Fin 2 ⊕ Fin 5) F →ₐ[F] MvPolynomial (Fin 4) F :=
  MvPolynomial.aeval fun v => match v with
    | Sum.inl _ => 0
    | Sum.inr 0 => MvPolynomial.X 0
    | Sum.inr 1 => 0
    | Sum.inr 2 => MvPolynomial.X 1
    | Sum.inr 3 => MvPolynomial.X 2
    | Sum.inr 4 => MvPolynomial.X 3

private lemma orbit1Pi_X_inl {F : Type*} [CommRing F] (x : Fin 2) :
    orbit1Pi F (MvPolynomial.X (Sum.inl x)) = 0 := by
  simp [orbit1Pi]

private lemma orbit1Pi_X_inr {F : Type*} [CommRing F] (y : Fin 5) :
    orbit1Pi F (MvPolynomial.X (Sum.inr y)) =
      match y with
      | 0 => MvPolynomial.X 0
      | 1 => 0
      | 2 => MvPolynomial.X 1
      | 3 => MvPolynomial.X 2
      | 4 => MvPolynomial.X 3 := by
  fin_cases y <;> simp [orbit1Pi]

/-- Orbit 1 (`a22 = 0`) requires at least `6` product gates in any unbounded fan-in arithmetic
    circuit over EVERY field `F` (`2` from `{b21, b22}` elimination + `4` linear independence
    rank of the 4 remaining bilinear outputs). -/
theorem orbit1_unbounded_fanin_lb :
    ∀ (F : Type*) [Field F] (C : ArithCircuit F (Fin 7)),
      C.computes (orbitPolys F .orbit1) → 6 ≤ C.productCount := by
  intro F _ C hC
  classical
  let C₁ := C.renameVars orbit1VarEquiv
  have hC₁_pc : C₁.productCount = C.productCount := C.renameVars_productCount orbit1VarEquiv
  have hC₁_comp : C₁.computes (orbit1Target F) := by
    have h := C.renameVars_computes orbit1VarEquiv hC
    rwa [orbitPolys_orbit1_rename] at h
  let S : CircuitSeq F (Fin 2 ⊕ Fin 5) C₁.productCount := C₁.toCircuitSeq
  have hS_comp : S.computes (orbit1Target F) := C₁.toCircuitSeq_computes (orbit1Target F) hC₁_comp
  obtain ⟨res, hres⟩ := eliminate_loop S (orbit1Target F) hS_comp 2
  -- Using `project_psi_of_elimResult`, the sub-target `[c21, c22]` always projects into `X₂`.
  have _hproj_c2 : ∃ C' : ArithCircuit F (Fin 5),
      C'.computes [MvPolynomial.X 2 * MvPolynomial.X 3, MvPolynomial.X 2 * MvPolynomial.X 4] ∧
      C'.productCount = res.st.A.card := by
    refine project_psi_of_elimResult res
      [MvPolynomial.X 2 * MvPolynomial.X 3, MvPolynomial.X 2 * MvPolynomial.X 4] fun g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      simp [orbit1Target, map_mul, MvPolynomial.rename_X]
  -- Prove unconditionally `res.st.A.card + 2 ≤ C.productCount`.
  have hA_plus2 : res.st.A.card + 2 ≤ C.productCount := by
    rw [← hC₁_pc]
    rcases hres with ⟨hE2, hle⟩ | ⟨_, hdone⟩
    · exact hle
    · have h0_mem : (0 : Fin 2) ∈ res.st.E := by
        by_contra hnx
        let m : (Fin 2 ⊕ Fin 5) →₀ ℕ :=
          Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inl 0) 1
        have hm_deg : m.sum (fun _ k => k) = 2 := totalDegree_monomial_two_add _ _
        have hx_m : Sum.inl (0 : Fin 2) ∈ m.support := by
          dsimp only [m]
          rw [add_comm]
          exact mem_support_single_add_single (Sum.inl 0) (Sum.inr 1)
        have hzero : ∀ p ∈ Submodule.span F (affineActive F res.st.E (Fin 5) ∪
            (res.st.q_cur '' ↑res.st.A)), p.coeff m = 0 := by
          refine coeff_deg2_mem_affineActive_zero res.st.E _ m hm_deg 0 hx_m ?_
          rintro q ⟨k, hkA, rfl⟩
          exact hdone k hkA 0
        let g₀ : MvPolynomial (Fin 2 ⊕ Fin 5) F :=
          MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 3) +
            MvPolynomial.X (Sum.inr 1) * MvPolynomial.X (Sum.inl 0)
        have hg₀_mem : g₀ ∈ orbit1Target F := by simp [orbit1Target, g₀]
        have hσ_g₀ : res.σ g₀ = g₀ := by
          simp [g₀, res.fixes_X₂, res.fixes_compl 0 hnx]
        have hcoeff0 := hzero (res.σ g₀) (res.target_mem g₀ hg₀_mem)
        rw [hσ_g₀] at hcoeff0
        have h10 : g₀.coeff m = 1 := by
          have hleft : (MvPolynomial.X (Sum.inr 0 : Fin 2 ⊕ Fin 5) *
              MvPolynomial.X (Sum.inr 3) : MvPolynomial (Fin 2 ⊕ Fin 5) F).coeff m = 0 := by
            rw [← pow_one (MvPolynomial.X (Sum.inr 0 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              ← pow_one (MvPolynomial.X (Sum.inr 3 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq
            have h0 := DFunLike.congr_fun heq (Sum.inl 0)
            simp [m] at h0
          have hright : (MvPolynomial.X (Sum.inr 1 : Fin 2 ⊕ Fin 5) *
              MvPolynomial.X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 5) F).coeff m = 1 := by
            rw [← pow_one (MvPolynomial.X (Sum.inr 1 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              ← pow_one (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
              ite_eq_left rfl]
          dsimp only [g₀]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          exact (congrArg₂ (· + ·) hleft hright).trans (zero_add 1)
        exact one_ne_zero (h10.symm.trans hcoeff0)
      have h1_mem : (1 : Fin 2) ∈ res.st.E := by
        by_contra hnx
        let m : (Fin 2 ⊕ Fin 5) →₀ ℕ :=
          Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inl 1) 1
        have hm_deg : m.sum (fun _ k => k) = 2 := totalDegree_monomial_two_add _ _
        have hx_m : Sum.inl (1 : Fin 2) ∈ m.support := by
          dsimp only [m]
          rw [add_comm]
          exact mem_support_single_add_single (Sum.inl 1) (Sum.inr 1)
        have hzero : ∀ p ∈ Submodule.span F (affineActive F res.st.E (Fin 5) ∪
            (res.st.q_cur '' ↑res.st.A)), p.coeff m = 0 := by
          refine coeff_deg2_mem_affineActive_zero res.st.E _ m hm_deg 1 hx_m ?_
          rintro q ⟨k, hkA, rfl⟩
          exact hdone k hkA 1
        let g₁ : MvPolynomial (Fin 2 ⊕ Fin 5) F :=
          MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 4) +
            MvPolynomial.X (Sum.inr 1) * MvPolynomial.X (Sum.inl 1)
        have hg₁_mem : g₁ ∈ orbit1Target F := by simp [orbit1Target, g₁]
        have hσ_g₁ : res.σ g₁ = g₁ := by
          simp [g₁, res.fixes_X₂, res.fixes_compl 1 hnx]
        have hcoeff0 := hzero (res.σ g₁) (res.target_mem g₁ hg₁_mem)
        rw [hσ_g₁] at hcoeff0
        have h10 : g₁.coeff m = 1 := by
          have hleft : (MvPolynomial.X (Sum.inr 0 : Fin 2 ⊕ Fin 5) *
              MvPolynomial.X (Sum.inr 4) : MvPolynomial (Fin 2 ⊕ Fin 5) F).coeff m = 0 := by
            rw [← pow_one (MvPolynomial.X (Sum.inr 0 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              ← pow_one (MvPolynomial.X (Sum.inr 4 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq
            have h0 := DFunLike.congr_fun heq (Sum.inl 1)
            simp [m] at h0
          have hright : (MvPolynomial.X (Sum.inr 1 : Fin 2 ⊕ Fin 5) *
              MvPolynomial.X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ Fin 5) F).coeff m = 1 := by
            rw [← pow_one (MvPolynomial.X (Sum.inr 1 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              ← pow_one (MvPolynomial.X (Sum.inl 1 : Fin 2 ⊕ Fin 5) : MvPolynomial (Fin 2 ⊕ Fin 5) F),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
              ite_eq_left rfl]
          dsimp only [g₁]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          exact (congrArg₂ (· + ·) hleft hright).trans (zero_add 1)
        exact one_ne_zero (h10.symm.trans hcoeff0)
      have hE_all : ∀ x : Fin 2, x ∈ res.st.E := fun x => by fin_cases x <;> assumption
      have hE_univ : res.st.E = Finset.univ := Finset.eq_univ_iff_forall.mpr hE_all
      have hE_card : res.st.E.card = 2 := by rw [hE_univ, Finset.card_fin]
      have hca := res.card_add
      omega
  -- Kill `X₁` and `a12 = Sum.inr 1`, leaving `[a11*b11, a11*b12, a21*b11, a21*b12]` in `Fin 4`.
  let Ψ : MvPolynomial (Fin 2 ⊕ Fin 5) F →ₗ[F] MvPolynomial (Fin 4) F :=
    (MvPolynomial.homogeneousComponent 2).comp (orbit1Pi F).toLinearMap
  let T : Fin 4 → MvPolynomial (Fin 4) F := fun i => match i with
    | 0 => MvPolynomial.X 0 * MvPolynomial.X 2
    | 1 => MvPolynomial.X 0 * MvPolynomial.X 3
    | 2 => MvPolynomial.X 1 * MvPolynomial.X 2
    | 3 => MvPolynomial.X 1 * MvPolynomial.X 3
  let eA : Fin res.st.A.card ≃o res.st.A := res.st.A.orderIsoOfFin rfl
  let Q : Fin res.st.A.card → MvPolynomial (Fin 4) F := fun j => Ψ (res.st.q_cur (eA j).1)
  have hΨ_aff : ∀ g ∈ affineActive F res.st.E (Fin 5), Ψ g = 0 := by
    intro g hg
    dsimp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rcases hg with rfl | ⟨v, _, rfl⟩
    · rw [map_one]
      exact MvPolynomial.homogeneousComponent_eq_zero 2 _ (by rw [MvPolynomial.totalDegree_one]; omega)
    · rcases v with x | y
      · rw [orbit1Pi_X_inl, map_zero]
      · rw [orbit1Pi_X_inr]
        fin_cases y
        · exact MvPolynomial.homogeneousComponent_eq_zero 2 _ (by rw [MvPolynomial.totalDegree_X]; omega)
        · simp
        · exact MvPolynomial.homogeneousComponent_eq_zero 2 _ (by rw [MvPolynomial.totalDegree_X]; omega)
        · exact MvPolynomial.homogeneousComponent_eq_zero 2 _ (by rw [MvPolynomial.totalDegree_X]; omega)
        · exact MvPolynomial.homogeneousComponent_eq_zero 2 _ (by rw [MvPolynomial.totalDegree_X]; omega)
  have hT_mem : ∀ i : Fin 4, T i ∈ Submodule.span F (Set.range Q) := by
    have hmap_span : ∀ g ∈ orbit1Target F, Ψ (res.σ g) ∈ Submodule.span F (Set.range Q) := by
      intro g hg
      have hmap : Ψ (res.σ g) ∈
          Submodule.map Ψ (Submodule.span F (affineActive F res.st.E (Fin 5) ∪
            (res.st.q_cur '' ↑res.st.A))) :=
        Submodule.mem_map_of_mem (res.target_mem g hg)
      rw [Submodule.map_span] at hmap
      have hle : Submodule.span F (Ψ '' (affineActive F res.st.E (Fin 5) ∪
          (res.st.q_cur '' ↑res.st.A))) ≤ Submodule.span F (Set.range Q) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, hu, rfl⟩
        rcases hu with hu | ⟨j, hjA, rfl⟩
        · rw [hΨ_aff u hu]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨eA.symm ⟨j, hjA⟩, by
            dsimp only [Q]
            rw [congrArg Subtype.val (eA.apply_symm_apply ⟨j, hjA⟩)]⟩
      exact hle hmap
    have hhom_T : ∀ a b : Fin 4,
        MvPolynomial.homogeneousComponent 2
          (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 4) F) =
          MvPolynomial.X a * MvPolynomial.X b := fun a b =>
      MvPolynomial.homogeneousComponent_eq_self
        ((MvPolynomial.isHomogeneous_X F a).mul (MvPolynomial.isHomogeneous_X F b))
    intro i
    fin_cases i
    · have hg0 : MvPolynomial.X (Sum.inr 0 : Fin 2 ⊕ Fin 5) * MvPolynomial.X (Sum.inr 3) +
          MvPolynomial.X (Sum.inr 1) * MvPolynomial.X (Sum.inl 0) ∈ orbit1Target F := by
        simp [orbit1Target]
      have hmem := hmap_span _ hg0
      dsimp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hmem
      rw [map_add, map_mul, map_mul, res.fixes_X₂, res.fixes_X₂, res.fixes_X₂,
        map_add, map_mul, map_mul, orbit1Pi_X_inr, orbit1Pi_X_inr, orbit1Pi_X_inr] at hmem
      simpa [T, hhom_T 0 2] using hmem
    · have hg1 : MvPolynomial.X (Sum.inr 0 : Fin 2 ⊕ Fin 5) * MvPolynomial.X (Sum.inr 4) +
          MvPolynomial.X (Sum.inr 1) * MvPolynomial.X (Sum.inl 1) ∈ orbit1Target F := by
        simp [orbit1Target]
      have hmem := hmap_span _ hg1
      dsimp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hmem
      rw [map_add, map_mul, map_mul, res.fixes_X₂, res.fixes_X₂, res.fixes_X₂,
        map_add, map_mul, map_mul, orbit1Pi_X_inr, orbit1Pi_X_inr, orbit1Pi_X_inr] at hmem
      simpa [T, hhom_T 0 3] using hmem
    · have hg2 : MvPolynomial.X (Sum.inr 2 : Fin 2 ⊕ Fin 5) * MvPolynomial.X (Sum.inr 3) ∈
          orbit1Target F := by
        simp [orbit1Target]
      have hmem := hmap_span _ hg2
      dsimp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hmem
      rw [map_mul, res.fixes_X₂, res.fixes_X₂, map_mul, orbit1Pi_X_inr, orbit1Pi_X_inr] at hmem
      simpa [T, hhom_T 1 2] using hmem
    · have hg3 : MvPolynomial.X (Sum.inr 2 : Fin 2 ⊕ Fin 5) * MvPolynomial.X (Sum.inr 4) ∈
          orbit1Target F := by
        simp [orbit1Target]
      have hmem := hmap_span _ hg3
      dsimp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hmem
      rw [map_mul, res.fixes_X₂, res.fixes_X₂, map_mul, orbit1Pi_X_inr, orbit1Pi_X_inr] at hmem
      simpa [T, hhom_T 1 3] using hmem
  have hli : LinearIndependent F T := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let m : Fin 4 → (Fin 4 →₀ ℕ) := fun k => match k with
      | 0 => Finsupp.single 0 1 + Finsupp.single 2 1
      | 1 => Finsupp.single 0 1 + Finsupp.single 3 1
      | 2 => Finsupp.single 1 1 + Finsupp.single 2 1
      | 3 => Finsupp.single 1 1 + Finsupp.single 3 1
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (m i)) hc
    simp only [AddMonoidAlgebra.coeff_zero, Fin.sum_univ_four, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
    fin_cases i
    · have hc0 := coeff_X_mul_X_pair_fin4 (F := F) 0 2 0 2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      have hc1 := coeff_X_mul_X_pair_fin4 (F := F) 0 3 0 2 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      have hc2 := coeff_X_mul_X_pair_fin4 (F := F) 1 2 0 2 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      have hc3 := coeff_X_mul_X_pair_fin4 (F := F) 1 3 0 2 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      simpa [T, m, hc0, hc1, hc2, hc3] using hcoeff
    · have hc0 := coeff_X_mul_X_pair_fin4 (F := F) 0 2 0 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      have hc1 := coeff_X_mul_X_pair_fin4 (F := F) 0 3 0 3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      have hc2 := coeff_X_mul_X_pair_fin4 (F := F) 1 2 0 3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      have hc3 := coeff_X_mul_X_pair_fin4 (F := F) 1 3 0 3 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      simpa [T, m, hc0, hc1, hc2, hc3] using hcoeff
    · have hc0 := coeff_X_mul_X_pair_fin4 (F := F) 0 2 1 2 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      have hc1 := coeff_X_mul_X_pair_fin4 (F := F) 0 3 1 2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
      have hc2 := coeff_X_mul_X_pair_fin4 (F := F) 1 2 1 2 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      have hc3 := coeff_X_mul_X_pair_fin4 (F := F) 1 3 1 2 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
      simpa [T, m, hc0, hc1, hc2, hc3] using hcoeff
    · have hc0 := coeff_X_mul_X_pair_fin4 (F := F) 0 2 1 3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
      have hc1 := coeff_X_mul_X_pair_fin4 (F := F) 0 3 1 3 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      have hc2 := coeff_X_mul_X_pair_fin4 (F := F) 1 2 1 3 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
      have hc3 := coeff_X_mul_X_pair_fin4 (F := F) 1 3 1 3 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
      simpa [T, m, hc0, hc1, hc2, hc3] using hcoeff
  have h4_le : 4 ≤ res.st.A.card :=
    card_span_ge_of_linearIndependent T Q hli hT_mem
  omega

end Orbit1LowerBound

end UnboundedFanInM2
