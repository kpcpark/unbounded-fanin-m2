import UnboundedFanInM2.M2HessianAndOrbit1
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Module 5: Quadratic Span Lower Bound (`C_2 ≥ 6`) via Strassen Commutator & UFD Confinement

Accompanying `arXiv:2611.23622v1` (*Partial Homogenization and the Structure of Optimal Algebraic Algorithms*):
1. `strassen_commutator_rank_lb` (every `[Field F]`) & `orbit2_bilinear_rank_ge_six` via idempotent projection `Π`
   (without Cauchy–Binet).
2. `pure_B_ufd_confinement` (every `[Field F]`) via UFD support kernel confinement in `MvPolynomial B' F`.
3. `orbit_linearIndependent` and `orbit_c2_ge_six`: `QuadraticSpanBound F (Fin 7) (orbitPolys F orb) 5 → False`
   for all five non-trivial orbits `orbit2, orbit3a, orbit3b, orbit4, orbit5` over every `(2 : F) ≠ 0`.
-/

open scoped BigOperators

namespace UnboundedFanInM2

open Matrix Submodule Module

/-! ## Section 1: Strassen 1983 Commutator Rank Bound & Orbit 2 Bilinear Lower Bound -/

section StrassenCommutator

lemma matrix_rank_add_le {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A B : Matrix m n F) :
    (A + B).rank ≤ A.rank + B.rank := by
  classical
  have hadd : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext x i
    simp
  rw [Matrix.rank, Matrix.rank, Matrix.rank, ← Nat.cast_le (α := Cardinal), Nat.cast_add,
    Submodule.finrank_eq_rank, Submodule.finrank_eq_rank, Submodule.finrank_eq_rank]
  change (A + B).mulVecLin.rank ≤ A.mulVecLin.rank + B.mulVecLin.rank
  rw [hadd]
  exact LinearMap.rank_add_le A.mulVecLin B.mulVecLin

lemma matrix_rank_neg {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n F) :
    (-A).rank = A.rank := by
  have hr : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVec_neg]
    · rintro ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVec_neg]
  simp only [Matrix.rank]
  rw [hr]

private lemma matrix_rank_sub_le {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A B : Matrix m n F) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact (matrix_rank_add_le A (-B)).trans (by rw [matrix_rank_neg])

private lemma span_range_eq_univ_sum {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {r : ℕ} (f : Fin r → M) {x : M} (hx : x ∈ Submodule.span F { f k | k : Fin r }) :
    ∃ α : Fin r → F, x = ∑ k : Fin r, α k • f k := by
  have hset : { f k | k : Fin r } = Set.range f := rfl
  rw [hset, Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, ?_⟩
  rw [← hc]
  exact Finsupp.sum_fintype c (fun k a => a • f k) (fun _ => zero_smul _ _)

private lemma det_diag_one_one_neg_one_neg_one {F : Type*} [CommRing F] :
    (!![(1 : F), 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] : Matrix (Fin 4) (Fin 4) F).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ_zero_eq_one, Matrix.det_fin_three, Fin.succAbove]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]

private lemma det_diag_neg_one_neg_one_one_one {F : Type*} [CommRing F] :
    (!![(-1 : F), 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) F).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ_zero_eq_one, Matrix.det_fin_three, Fin.succAbove]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]

/-- **Strassen (1983) Commutator Rank Lower Bound** over EVERY field `F`:
    if `S_a, S_b, S_c` lie in the span of `r` rank-1 matrices `u k ⊗ v k` and `IsUnit S_a.det`,
    then `2 * n + rank [S_b * S_a⁻¹, S_c * S_a⁻¹] ≤ 2 * r`. -/
theorem strassen_commutator_rank_lb :
    ∀ (F : Type*) [Field F] (n r : ℕ) (S_a S_b S_c : Matrix (Fin n) (Fin n) F),
      IsUnit S_a.det →
      ∀ (u v : Fin r → Fin n → F),
        S_a ∈ Submodule.span F { Matrix.vecMulVec (u k) (v k) | k : Fin r } →
        S_b ∈ Submodule.span F { Matrix.vecMulVec (u k) (v k) | k : Fin r } →
        S_c ∈ Submodule.span F { Matrix.vecMulVec (u k) (v k) | k : Fin r } →
        2 * n + Matrix.rank (S_b * S_a⁻¹ * (S_c * S_a⁻¹) - S_c * S_a⁻¹ * (S_b * S_a⁻¹)) ≤ 2 * r := by
  intro F _ n r S_a S_b S_c hdet u v hSa hSb hSc
  classical
  obtain ⟨α, hSa_eq⟩ := span_range_eq_univ_sum (fun k => Matrix.vecMulVec (u k) (v k)) hSa
  obtain ⟨β, hSb_eq⟩ := span_range_eq_univ_sum (fun k => Matrix.vecMulVec (u k) (v k)) hSb
  obtain ⟨γ, hSc_eq⟩ := span_range_eq_univ_sum (fun k => Matrix.vecMulVec (u k) (v k)) hSc
  let I := { k : Fin r // α k ≠ 0 }
  let J₀ := { k : Fin r // α k = 0 }
  let eIJ : I ⊕ J₀ ≃ Fin r :=
    { toFun := fun x => match x with | Sum.inl k => k.1 | Sum.inr k => k.1
      invFun := fun k => if h : α k ≠ 0 then Sum.inl ⟨k, h⟩ else Sum.inr ⟨k, not_ne_iff.mp h⟩
      left_inv := fun x => by
        cases x with
        | inl k => simp [k.2]
        | inr k => simp [k.2]
      right_inv := fun k => by
        by_cases h : α k ≠ 0 <;> simp [h] }
  have hcard_sum : Fintype.card I + Fintype.card J₀ = r := by
    rw [← Fintype.card_sum, Fintype.card_congr eIJ, Fintype.card_fin]
  let U_I : Matrix (Fin n) I F := fun i k => u k.1 i
  let V_I : Matrix I (Fin n) F := fun k j => α k.1 * v k.1 j
  let D_b : Matrix I I F := Matrix.diagonal fun k => β k.1 / α k.1
  let D_c : Matrix I I F := Matrix.diagonal fun k => γ k.1 / α k.1
  let U_J : Matrix (Fin n) J₀ F := fun i k => u k.1 i
  let V_J : Matrix J₀ (Fin n) F := fun k j => v k.1 j
  let D_Jb : Matrix J₀ J₀ F := Matrix.diagonal fun k => β k.1
  let D_Jc : Matrix J₀ J₀ F := Matrix.diagonal fun k => γ k.1
  have heIJ_inl : ∀ k : I, eIJ (Sum.inl k) = k.1 := fun _ => rfl
  have heIJ_inr : ∀ k : J₀, eIJ (Sum.inr k) = k.1 := fun _ => rfl
  have hSa_fac : S_a = U_I * V_I := by
    ext i j
    rw [hSa_eq, Matrix.sum_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    conv_lhs => rw [← Equiv.sum_comp eIJ]
    rw [Fintype.sum_sum_type]
    simp only [heIJ_inl, heIJ_inr]
    have hzero : ∑ k : J₀, α k.1 * (u k.1 i * v k.1 j) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [k.2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [U_I, V_I]
    ring
  have hSb_fac : S_b = U_I * D_b * V_I + U_J * D_Jb * V_J := by
    have hUI_Db : ∀ i : Fin n, ∀ k : I, (U_I * D_b) i k = u k.1 i * (β k.1 / α k.1) := fun i k => by
      dsimp only [D_b]
      rw [Matrix.mul_diagonal]
    have hUJ_DJb : ∀ i : Fin n, ∀ k : J₀, (U_J * D_Jb) i k = u k.1 i * β k.1 := fun i k => by
      dsimp only [D_Jb]
      rw [Matrix.mul_diagonal]
    ext i j
    rw [hSb_eq, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    conv_lhs => rw [← Equiv.sum_comp eIJ]
    rw [Fintype.sum_sum_type]
    simp only [heIJ_inl, heIJ_inr]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hUI_Db]
      dsimp only [V_I]
      have hdiv : (β k.1 / α k.1) * α k.1 = β k.1 := div_mul_cancel₀ _ k.2
      calc β k.1 * (u k.1 i * v k.1 j) = ((β k.1 / α k.1) * α k.1) * (u k.1 i * v k.1 j) := by rw [hdiv]
        _ = u k.1 i * (β k.1 / α k.1) * (α k.1 * v k.1 j) := by ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hUJ_DJb]
      dsimp only [V_J]
      ring
  have hSc_fac : S_c = U_I * D_c * V_I + U_J * D_Jc * V_J := by
    have hUI_Dc : ∀ i : Fin n, ∀ k : I, (U_I * D_c) i k = u k.1 i * (γ k.1 / α k.1) := fun i k => by
      dsimp only [D_c]
      rw [Matrix.mul_diagonal]
    have hUJ_DJc : ∀ i : Fin n, ∀ k : J₀, (U_J * D_Jc) i k = u k.1 i * γ k.1 := fun i k => by
      dsimp only [D_Jc]
      rw [Matrix.mul_diagonal]
    ext i j
    rw [hSc_eq, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    conv_lhs => rw [← Equiv.sum_comp eIJ]
    rw [Fintype.sum_sum_type]
    simp only [heIJ_inl, heIJ_inr]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hUI_Dc]
      dsimp only [V_I]
      have hdiv : (γ k.1 / α k.1) * α k.1 = γ k.1 := div_mul_cancel₀ _ k.2
      calc γ k.1 * (u k.1 i * v k.1 j) = ((γ k.1 / α k.1) * α k.1) * (u k.1 i * v k.1 j) := by rw [hdiv]
        _ = u k.1 i * (γ k.1 / α k.1) * (α k.1 * v k.1 j) := by ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hUJ_DJc]
      dsimp only [V_J]
      ring
  let P : Matrix I I F := V_I * S_a⁻¹ * U_I
  have hSa_inv : S_a * S_a⁻¹ = 1 := Matrix.mul_nonsing_inv S_a hdet
  have hInv_Sa : S_a⁻¹ * S_a = 1 := Matrix.nonsing_inv_mul S_a hdet
  have hUP : U_I * P = U_I := by
    dsimp only [P]
    calc U_I * (V_I * S_a⁻¹ * U_I) = (U_I * V_I) * S_a⁻¹ * U_I := by simp [Matrix.mul_assoc]
      _ = S_a * S_a⁻¹ * U_I := by rw [← hSa_fac]
      _ = (1 : Matrix (Fin n) (Fin n) F) * U_I := by rw [hSa_inv]
      _ = U_I := Matrix.one_mul _
  have hPV : P * V_I = V_I := by
    dsimp only [P]
    calc (V_I * S_a⁻¹ * U_I) * V_I = V_I * (S_a⁻¹ * (U_I * V_I)) := by simp [Matrix.mul_assoc]
      _ = V_I * (S_a⁻¹ * S_a) := by rw [← hSa_fac]
      _ = V_I * (1 : Matrix (Fin n) (Fin n) F) := by rw [hInv_Sa]
      _ = V_I := Matrix.mul_one _
  have hP_idem : P * P = P := by
    dsimp only [P]
    calc (V_I * S_a⁻¹ * U_I) * (V_I * S_a⁻¹ * U_I)
        = V_I * (S_a⁻¹ * (U_I * V_I)) * S_a⁻¹ * U_I := by simp [Matrix.mul_assoc]
      _ = V_I * (S_a⁻¹ * S_a) * S_a⁻¹ * U_I := by rw [← hSa_fac]
      _ = V_I * (1 : Matrix (Fin n) (Fin n) F) * S_a⁻¹ * U_I := by rw [hInv_Sa]
      _ = V_I * S_a⁻¹ * U_I := by rw [Matrix.mul_one]
  have hP_null : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  have hn_le_P : n ≤ P.rank := by
    have hSa_rank : S_a.rank = n := by
      simpa [Fintype.card_fin] using Matrix.rank_of_det_mem_nonZeroDivisors hdet.mem_nonZeroDivisors
    have hUPV : U_I * P * V_I = S_a := by rw [hUP, hSa_fac]
    calc n = S_a.rank := hSa_rank.symm
      _ = (U_I * P * V_I).rank := by rw [hUPV]
      _ ≤ (U_I * P).rank := Matrix.rank_mul_le_left _ _
      _ ≤ P.rank := Matrix.rank_mul_le_right _ _
  have hP_add : P.rank + (1 - P).rank ≤ Fintype.card I :=
    Matrix.rank_add_rank_le_card_of_mul_eq_zero hP_null
  have h1P_le : n + (1 - P).rank ≤ Fintype.card I := le_trans (add_le_add_left hn_le_P _) hP_add
  let X_b := S_b * S_a⁻¹
  let X_c := S_c * S_a⁻¹
  let B_I := U_I * D_b * V_I * S_a⁻¹
  let B_J := U_J * D_Jb * V_J * S_a⁻¹
  let C_I := U_I * D_c * V_I * S_a⁻¹
  let C_J := U_J * D_Jc * V_J * S_a⁻¹
  have hXb : X_b = B_I + B_J := by
    dsimp only [X_b, B_I, B_J]
    rw [hSb_fac, Matrix.add_mul]
  have hXc : X_c = C_I + C_J := by
    dsimp only [X_c, C_I, C_J]
    rw [hSc_fac, Matrix.add_mul]
  have hDbDc : D_b * D_c = D_c * D_b := by
    ext i j
    simp only [D_b, D_c, Matrix.diagonal_mul_diagonal, mul_comm]
  have hBI_CI : B_I * C_I - C_I * B_I =
      -((U_I * D_b) * (1 - P) * (D_c * V_I * S_a⁻¹)) +
        (U_I * D_c) * (1 - P) * (D_b * V_I * S_a⁻¹) := by
    have h1 : B_I * C_I = U_I * (D_b * P * D_c) * V_I * S_a⁻¹ := by
      dsimp only [B_I, C_I, P]
      simp only [Matrix.mul_assoc]
    have h2 : C_I * B_I = U_I * (D_c * P * D_b) * V_I * S_a⁻¹ := by
      dsimp only [B_I, C_I, P]
      simp only [Matrix.mul_assoc]
    rw [h1, h2]
    have hmid : D_b * P * D_c - D_c * P * D_b =
        -(D_b * (1 - P) * D_c) + D_c * (1 - P) * D_b := by
      calc D_b * P * D_c - D_c * P * D_b
          = D_b * P * D_c - D_b * 1 * D_c + (D_c * 1 * D_b - D_c * P * D_b) := by
              rw [Matrix.mul_one, Matrix.mul_one, hDbDc]; abel
        _ = -(D_b * (1 - P) * D_c) + D_c * (1 - P) * D_b := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
    calc U_I * (D_b * P * D_c) * V_I * S_a⁻¹ - U_I * (D_c * P * D_b) * V_I * S_a⁻¹
        = U_I * (D_b * P * D_c - D_c * P * D_b) * V_I * S_a⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = U_I * (-(D_b * (1 - P) * D_c) + D_c * (1 - P) * D_b) * V_I * S_a⁻¹ := by rw [hmid]
      _ = -((U_I * D_b) * (1 - P) * (D_c * V_I * S_a⁻¹)) +
            (U_I * D_c) * (1 - P) * (D_b * V_I * S_a⁻¹) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  let T₁ := -((U_I * D_b) * (1 - P) * (D_c * V_I * S_a⁻¹))
  let T₂ := (U_I * D_c) * (1 - P) * (D_b * V_I * S_a⁻¹)
  let T₃ := U_J * (D_Jb * V_J * S_a⁻¹ * X_c - D_Jc * V_J * S_a⁻¹ * X_b)
  let T₄ := (B_I * U_J * D_Jc - C_I * U_J * D_Jb) * (V_J * S_a⁻¹)
  have hcomm_eq : X_b * X_c - X_c * X_b = T₁ + T₂ + (T₃ + T₄) := by
    have hT12 : T₁ + T₂ = B_I * C_I - C_I * B_I := hBI_CI.symm
    have hT3 : T₃ = B_J * X_c - C_J * X_b := by
      dsimp only [T₃, B_J, C_J]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
    have hT4 : T₄ = B_I * C_J - C_I * B_J := by
      dsimp only [T₄, B_J, C_J]
      simp only [Matrix.sub_mul, Matrix.mul_assoc]
    rw [hT12, hT3, hT4, hXb, hXc]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  have hT1_rk : T₁.rank ≤ (1 - P).rank := by
    dsimp only [T₁]
    rw [matrix_rank_neg]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hT2_rk : T₂.rank ≤ (1 - P).rank := by
    dsimp only [T₂]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hT3_rk : T₃.rank ≤ Fintype.card J₀ := by
    dsimp only [T₃]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width U_J)
  have hT4_rk : T₄.rank ≤ Fintype.card J₀ := by
    dsimp only [T₄]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height (V_J * S_a⁻¹))
  have hcomm_rk : (X_b * X_c - X_c * X_b).rank ≤
      (1 - P).rank + (1 - P).rank + (Fintype.card J₀ + Fintype.card J₀) := by
    rw [hcomm_eq]
    have h1 := matrix_rank_add_le (T₁ + T₂) (T₃ + T₄)
    have h2 := matrix_rank_add_le T₁ T₂
    have h3 := matrix_rank_add_le T₃ T₄
    omega
  change 2 * n + (X_b * X_c - X_c * X_b).rank ≤ 2 * r
  omega

/-- Orbit 2 `(A', B)` bilinear matrices `S_0, S_1, S_2 : Matrix (Fin 4) (Fin 4) F` extracted as
    the `a11, a12, a21` slices of `orbitFun F .orbit2`. -/
private noncomputable def orbit2SliceMat (F : Type*) [CommRing F] (a : Fin 3) :
    Matrix (Fin 4) (Fin 4) F :=
  fun j b => (orbitFun F .orbit2 j).coeff
    (Finsupp.single ⟨a.val, by omega⟩ 1 + Finsupp.single ⟨b.val + 3, by omega⟩ 1)

private lemma coeff_X_mul_X_fin7 {F : Type*} [CommRing F] (u v i j : Fin 7) (hij : i ≠ j) :
    (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin 7) F).coeff
      (Finsupp.single i 1 + Finsupp.single j 1) =
      if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 1 else 0 := by
  have hmul : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin 7) F) =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [← pow_one (MvPolynomial.X u : MvPolynomial (Fin 7) F),
      ← pow_one (MvPolynomial.X v : MvPolynomial (Fin 7) F),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmul, MvPolynomial.coeff_monomial]
  have heq : Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
      (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
    constructor
    · intro h
      have hu := DFunLike.congr_fun h u
      have hv := DFunLike.congr_fun h v
      have hne_uv : u ≠ v := by
        rintro rfl
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hu
        by_cases hui : u = i
        · subst hui; simp [hij] at hu
        · by_cases huj : u = j
          · subst huj; simp [hij.symm] at hu
          · simp [hui, huj] at hu
      have hu_mem : u = i ∨ u = j := by
        by_contra hnone
        push Not at hnone
        simp [hne_uv, hnone.1, hnone.2] at hu
      have hv_mem : v = i ∨ v = j := by
        by_contra hnone
        push Not at hnone
        simp [hne_uv.symm, hnone.1, hnone.2] at hv
      rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
      · exact False.elim (hne_uv rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hne_uv rfl)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _
  by_cases h : (u = i ∧ v = j) ∨ (u = j ∧ v = i)
  · simp [heq, h]
  · simp [heq, h]

private lemma orbit2SliceMat_eq {F : Type*} [CommRing F] :
    orbit2SliceMat F 0 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] ∧
    orbit2SliceMat F 1 = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
    orbit2SliceMat F 2 = !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext j b
    fin_cases j <;> fin_cases b <;>
      simp [orbit2SliceMat, orbitFun, coeff_X_mul_X_fin7, Fin.reduceEq]

private lemma coeff_X_ab_fin7 {F : Type*} [CommRing F] (a a' : Fin 3) (b b' : Fin 4) :
    (MvPolynomial.X (Fin.castAdd 4 a') * MvPolynomial.X (Fin.natAdd 3 b') :
        MvPolynomial (Fin 7) F).coeff
      (Finsupp.single (Fin.castAdd 4 a) 1 + Finsupp.single (Fin.natAdd 3 b) 1) =
      if a' = a ∧ b' = b then 1 else 0 := by
  have hne : Fin.castAdd 4 a ≠ Fin.natAdd 3 b :=
    Fin.ne_of_val_ne (by simp; have := a.isLt; omega)
  rw [coeff_X_mul_X_fin7 _ _ _ _ hne]
  have hiff : (Fin.castAdd 4 a' = Fin.castAdd 4 a ∧ Fin.natAdd 3 b' = Fin.natAdd 3 b) ∨
      (Fin.castAdd 4 a' = Fin.natAdd 3 b ∧ Fin.natAdd 3 b' = Fin.castAdd 4 a) ↔ a' = a ∧ b' = b := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact ⟨Fin.ext (by simpa using congrArg Fin.val h1),
          Fin.ext (by simpa using congrArg Fin.val h2)⟩
      · exfalso
        have := congrArg Fin.val h1
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := a'.isLt
        omega
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
  by_cases h : a' = a ∧ b' = b
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hm => h (hiff.mp hm))]

/-- Over EVERY field `F`, Orbit 2 requires at least `6` `(A', B)` bilinear rank-1 products. -/
theorem orbit2_bilinear_rank_ge_six :
    ∀ (F : Type*) [Field F] (r : ℕ) (u v : Fin r → MvPolynomial (Fin 7) F),
      (∀ k, (u k).IsHomogeneous 1 ∧ ∀ i : Fin 7, 3 ≤ i.val → (u k).coeff (Finsupp.single i 1) = 0) →
      (∀ k, (v k).IsHomogeneous 1 ∧ ∀ i : Fin 7, i.val < 3 → (v k).coeff (Finsupp.single i 1) = 0) →
      (∀ j : Fin 4, orbitFun F .orbit2 j ∈ Submodule.span F (Set.range fun k => u k * v k)) →
      6 ≤ r := by
  intro F _ r u v hu hv hmem
  classical
  have hα : ∀ j : Fin 4, ∃ α : Fin r → F, orbitFun F .orbit2 j = ∑ k : Fin r, α k • (u k * v k) := by
    intro j
    exact span_range_eq_univ_sum (fun k => u k * v k) (hmem j)
  choose α hα using hα
  have hu_eq : ∀ k : Fin r, u k = ∑ a : Fin 3,
      MvPolynomial.C ((u k).coeff (Finsupp.single (Fin.castAdd 4 a) 1)) * MvPolynomial.X (Fin.castAdd 4 a) := by
    intro k
    have hdeg := (hu k).1.totalDegree_le
    have hc0 := (hu k).1.coeff_eq_zero (d := 0) (by simp)
    have hs := eq_C_add_sum_X_of_totalDegree_le_one hdeg
    rw [hc0, map_zero, zero_add] at hs
    conv_lhs => rw [hs]
    rw [Fin.sum_univ_seven, Fin.sum_univ_three]
    have h3 := (hu k).2 3 (by decide)
    have h4 := (hu k).2 4 (by decide)
    have h5 := (hu k).2 5 (by decide)
    have h6 := (hu k).2 6 (by decide)
    simp [h3, h4, h5, h6, add_assoc]
  have hv_eq : ∀ k : Fin r, v k = ∑ b : Fin 4,
      MvPolynomial.C ((v k).coeff (Finsupp.single (Fin.natAdd 3 b) 1)) * MvPolynomial.X (Fin.natAdd 3 b) := by
    intro k
    have hdeg := (hv k).1.totalDegree_le
    have hc0 := (hv k).1.coeff_eq_zero (d := 0) (by simp)
    have hs := eq_C_add_sum_X_of_totalDegree_le_one hdeg
    rw [hc0, map_zero, zero_add] at hs
    conv_lhs => rw [hs]
    rw [Fin.sum_univ_seven, Fin.sum_univ_four]
    have h0 := (hv k).2 0 (by decide)
    have h1 := (hv k).2 1 (by decide)
    have h2 := (hv k).2 2 (by decide)
    simp [h0, h1, h2, add_assoc]
  have huv_coeff : ∀ k : Fin r, ∀ a : Fin 3, ∀ b : Fin 4,
      (u k * v k).coeff (Finsupp.single (Fin.castAdd 4 a) 1 + Finsupp.single (Fin.natAdd 3 b) 1) =
        (u k).coeff (Finsupp.single (Fin.castAdd 4 a) 1) *
          (v k).coeff (Finsupp.single (Fin.natAdd 3 b) 1) := by
    intro k a b
    conv_lhs => rw [hu_eq k, hv_eq k]
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [mul_assoc, mul_left_comm (MvPolynomial.X _), ← mul_assoc, ← map_mul,
          MvPolynomial.coeff_C_mul, coeff_X_ab_fin7 a a b b]
        simp
      · intro b' _ hb'
        rw [mul_assoc, mul_left_comm (MvPolynomial.X _), ← mul_assoc, ← map_mul,
          MvPolynomial.coeff_C_mul, coeff_X_ab_fin7 a a b b']
        simp [hb']
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [mul_assoc, mul_left_comm (MvPolynomial.X _), ← mul_assoc, ← map_mul,
        MvPolynomial.coeff_C_mul, coeff_X_ab_fin7 a a' b b']
      simp [ha']
    · intro ha; exact absurd (Finset.mem_univ a) ha
  let u_vec : Fin r → Fin 4 → F := fun k j => α j k
  let v_vec : Fin r → Fin 4 → F := fun k b => (v k).coeff (Finsupp.single (Fin.natAdd 3 b) 1)
  have hslice_span : ∀ a : Fin 3,
      orbit2SliceMat F a ∈ Submodule.span F { Matrix.vecMulVec (u_vec k) (v_vec k) | k : Fin r } := by
    intro a
    have heq : orbit2SliceMat F a = ∑ k : Fin r,
        (u k).coeff (Finsupp.single (Fin.castAdd 4 a) 1) • Matrix.vecMulVec (u_vec k) (v_vec k) := by
      ext j b
      dsimp only [orbit2SliceMat]
      have hcast_eq : (⟨a.val, by omega⟩ : Fin 7) = Fin.castAdd 4 a := by ext; rfl
      have hnat_eq : (⟨b.val + 3, by omega⟩ : Fin 7) = Fin.natAdd 3 b := by ext; simp [Nat.add_comm]
      rw [hcast_eq, hnat_eq, hα j, MvPolynomial.coeff_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, huv_coeff k a b,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      dsimp only [u_vec, v_vec]
      ring
    rw [heq]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨hS0, hS1, hS2⟩ := orbit2SliceMat_eq (F := F)
  have hdet0 : IsUnit (orbit2SliceMat F 0).det := by
    rw [hS0, det_diag_one_one_neg_one_neg_one]
    exact isUnit_one
  have hlb := strassen_commutator_rank_lb F 4 r (orbit2SliceMat F 0) (orbit2SliceMat F 1)
    (orbit2SliceMat F 2) hdet0 u_vec v_vec (hslice_span 0) (hslice_span 1) (hslice_span 2)
  have hS0_inv : (orbit2SliceMat F 0)⁻¹ = orbit2SliceMat F 0 := by
    have hmul : orbit2SliceMat F 0 * orbit2SliceMat F 0 = 1 := by
      rw [hS0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    exact Matrix.inv_eq_right_inv hmul
  have hcomm_mat : orbit2SliceMat F 1 * (orbit2SliceMat F 0)⁻¹ * (orbit2SliceMat F 2 * (orbit2SliceMat F 0)⁻¹) -
      orbit2SliceMat F 2 * (orbit2SliceMat F 0)⁻¹ * (orbit2SliceMat F 1 * (orbit2SliceMat F 0)⁻¹) =
      !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    rw [hS0_inv, hS0, hS1, hS2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcomm_rk : Matrix.rank (orbit2SliceMat F 1 * (orbit2SliceMat F 0)⁻¹ *
      (orbit2SliceMat F 2 * (orbit2SliceMat F 0)⁻¹) -
      orbit2SliceMat F 2 * (orbit2SliceMat F 0)⁻¹ * (orbit2SliceMat F 1 * (orbit2SliceMat F 0)⁻¹)) = 4 := by
    rw [hcomm_mat]
    have hdet : (!![(-1 : F), 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] :
        Matrix (Fin 4) (Fin 4) F).det ≠ 0 := by
      rw [det_diag_neg_one_neg_one_one_one]; exact one_ne_zero
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  rw [hcomm_rk] at hlb
  omega

end StrassenCommutator

/-! ## Section 2: Pure-`B'` UFD Confinement Lemma -/

section PureBUFDConfinement

lemma mvPolynomial_irreducible_of_totalDegree_one {F σ : Type*} [Field F]
    {p : MvPolynomial σ F} (hp : p.totalDegree = 1) : Irreducible p := by
  refine MvPolynomial.irreducible_of_totalDegree_eq_one hp fun x hx => ?_
  have hp0 : p ≠ 0 := by
    intro h0
    simp [h0] at hp
  have hex : ∃ d : σ →₀ ℕ, p.coeff d ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hp0 (MvPolynomial.ext_iff.mpr fun d => by simpa using hnone d)
  obtain ⟨d, hd⟩ := hex
  have hx0 : x ≠ 0 := fun hx0 => hd (zero_dvd_iff.mp (hx0 ▸ hx d))
  exact isUnit_iff_ne_zero.mpr hx0

lemma mvPolynomial_prime_of_totalDegree_one {F σ : Type*} [Field F]
    {p : MvPolynomial σ F} (hp : p.totalDegree = 1) : Prime p :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (mvPolynomial_irreducible_of_totalDegree_one hp)

lemma linear_mul_eq_ufd {F B' : Type*} [Field F] {ℓ₀ m₀ ℓ m : MvPolynomial B' F}
    (hℓ₀ : ℓ₀.IsHomogeneous 1) (hm₀ : m₀.IsHomogeneous 1)
    (hℓ : ℓ.IsHomogeneous 1) (_hm : m.IsHomogeneous 1)
    (hne : ℓ₀ * m₀ ≠ 0) (heq : ℓ * m = ℓ₀ * m₀) :
    (∃ c : F, c ≠ 0 ∧ ℓ = c • ℓ₀ ∧ m = c⁻¹ • m₀) ∨
    (∃ c : F, c ≠ 0 ∧ ℓ = c • m₀ ∧ m = c⁻¹ • ℓ₀) := by
  have hℓ₀_ne : ℓ₀ ≠ 0 := left_ne_zero_of_mul hne
  have hm₀_ne : m₀ ≠ 0 := right_ne_zero_of_mul hne
  have hℓm_ne : ℓ * m ≠ 0 := by simpa [heq] using hne
  have hℓ_ne : ℓ ≠ 0 := left_ne_zero_of_mul hℓm_ne
  have hℓ_deg : ℓ.totalDegree = 1 := hℓ.totalDegree hℓ_ne
  have hℓ₀_deg : ℓ₀.totalDegree = 1 := hℓ₀.totalDegree hℓ₀_ne
  have hm₀_deg : m₀.totalDegree = 1 := hm₀.totalDegree hm₀_ne
  have hℓ_prime : Prime ℓ := mvPolynomial_prime_of_totalDegree_one hℓ_deg
  have hdvd : ℓ ∣ ℓ₀ * m₀ := ⟨m, heq.symm⟩
  have hstep : ∀ {f g : MvPolynomial B' F}, f ≠ 0 → g ≠ 0 →
      f.totalDegree = 1 → g.totalDegree = 1 → ℓ ∣ f → ℓ * m = f * g →
      ∃ c : F, c ≠ 0 ∧ ℓ = c • f ∧ m = c⁻¹ • g := by
    intro f g hf0 hg0 hfd _ hdvd_f hfg
    obtain ⟨q, hq⟩ := hdvd_f
    have hq0 : q ≠ 0 := fun h0 => hf0 (by simp [hq, h0])
    have hdeg_sum : f.totalDegree = ℓ.totalDegree + q.totalDegree := by
      rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hℓ_ne hq0]
    have hq_deg : q.totalDegree = 0 := by omega
    have hq_eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_deg
    let d : F := q.coeff 0
    have hd : q = MvPolynomial.C d := hq_eq
    have hd0 : d ≠ 0 := fun h0 => hq0 (by simp [hd, h0])
    have hfd_eq : f = d • ℓ := by
      rw [hq, hd, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm]
    have hℓ_eq : ℓ = d⁻¹ • f := by
      rw [hfd_eq, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    have hm_eq : m = d • g := by
      have hmul : f * (d⁻¹ • m) = f * g := by
        calc f * (d⁻¹ • m) = (d⁻¹ • f) * m := by
              simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
          _ = ℓ * m := by rw [← hℓ_eq]
          _ = f * g := hfg
      have hm_inv : d⁻¹ • m = g := mul_left_cancel₀ hf0 hmul
      rw [← hm_inv, smul_smul, mul_inv_cancel₀ hd0, one_smul]
    exact ⟨d⁻¹, inv_ne_zero hd0, hℓ_eq, by simpa [inv_inv] using hm_eq⟩
  rcases hℓ_prime.dvd_or_dvd hdvd with hl0 | hm0
  · exact Or.inl (hstep hℓ₀_ne hm₀_ne hℓ₀_deg hm₀_deg hl0 heq)
  · have hstep' := hstep hm₀_ne hℓ₀_ne hm₀_deg hℓ₀_deg hm0 (by rw [heq, mul_comm])
    exact Or.inr hstep'

private lemma eval_homogeneous_one {F B' : Type*} [Field F] [Fintype B'] [DecidableEq B']
    {ℓ : MvPolynomial B' F} (hℓ : ℓ.IsHomogeneous 1) (b : B' → F) :
    MvPolynomial.eval b ℓ = ∑ x : B', ℓ.coeff (Finsupp.single x 1) * b x := by
  have hc0 : ℓ.coeff 0 = 0 := hℓ.coeff_eq_zero (d := 0) (by simp)
  have hs := eq_C_add_sum_X_of_totalDegree_le_one hℓ.totalDegree_le
  rw [hc0, map_zero, zero_add] at hs
  conv_lhs => rw [hs]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma exists_nonzero_common_ker_of_card_ge_three {F B' : Type*} [Field F] [Fintype B']
    [DecidableEq B'] (hcard : 3 ≤ Fintype.card B')
    {ℓ_B m_B : MvPolynomial B' F} (hℓ : ℓ_B.IsHomogeneous 1) (hm : m_B.IsHomogeneous 1) :
    ∃ b : B' → F, b ≠ 0 ∧ MvPolynomial.eval b ℓ_B = 0 ∧ MvPolynomial.eval b m_B = 0 := by
  let L : (B' → F) →ₗ[F] F × F :=
    { toFun := fun b =>
        (∑ x : B', ℓ_B.coeff (Finsupp.single x 1) * b x,
         ∑ x : B', m_B.coeff (Finsupp.single x 1) * b x)
      map_add' := fun b₁ b₂ => by
        ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r b => by
        ext <;> simp [Finset.mul_sum, mul_left_comm] }
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank F (B' → F) = Fintype.card B' := Module.finrank_fintype_fun_eq_card F
  have hcod : Module.finrank F (F × F) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hrng : Module.finrank F (LinearMap.range L) ≤ 2 :=
    (Submodule.finrank_le _).trans_eq hcod
  have hker_pos : 0 < Module.finrank F (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨b, hb_ker, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hb_ker
  have hL0 := congrArg Prod.fst hb_ker
  have hL1 := congrArg Prod.snd hb_ker
  refine ⟨b, hb_ne, ?_, ?_⟩
  · simpa [L, eval_homogeneous_one hℓ b] using hL0
  · simpa [L, eval_homogeneous_one hm b] using hL1

private lemma aeval_substB_linear {F A' B' : Type*} [CommRing F]
    (b : B' → F) (ℓ_A : MvPolynomial A' F) (ℓ_B : MvPolynomial B' F) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y)))
      (MvPolynomial.rename Sum.inl ℓ_A + MvPolynomial.rename Sum.inr ℓ_B) =
      ℓ_A + MvPolynomial.C (MvPolynomial.eval b ℓ_B) := by
  rw [map_add, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  have h1 : MvPolynomial.aeval ((Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y))) ∘ Sum.inl) ℓ_A =
      ℓ_A := by
    change MvPolynomial.aeval MvPolynomial.X ℓ_A = ℓ_A
    exact MvPolynomial.aeval_X_left_apply ℓ_A
  have h2 : MvPolynomial.aeval ((Sum.elim (MvPolynomial.X (σ := A'))
      (fun y => MvPolynomial.C (b y))) ∘ Sum.inr) ℓ_B =
      MvPolynomial.C (MvPolynomial.eval b ℓ_B) := by
    change MvPolynomial.aeval (fun y : B' => (MvPolynomial.C (b y) : MvPolynomial A' F)) ℓ_B =
      MvPolynomial.C (MvPolynomial.eval b ℓ_B)
    induction ℓ_B using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq =>
      rw [map_add, hp, hq, ← map_add]
      congr 1
      exact (map_add (MvPolynomial.eval b) p q).symm
    | mul_X p x hp =>
      rw [map_mul, MvPolynomial.aeval_X, hp, ← map_mul]
      congr 1
      rw [map_mul, MvPolynomial.eval_X]
  rw [h1, h2]

/-- **Pure-`B'` UFD Confinement Lemma** over EVERY field `F`:
    if products `(ℓ_{i,A} + ℓ_{i,B}) * (m_{i,A} + m_{i,B})` (`i ∈ I`, `I.Nonempty`) share the same
    nonzero pure-`B'` quadratic component `Q_B = ℓ_{i,B} * m_{i,B} ≠ 0`, then every `ℓ_{i,B}, m_{i,B}`
    is a scalar multiple of `(ℓ_{i₀,B}, m_{i₀,B})`; evaluating `B'` at any `b* ∈ ker ℓ_{i₀,B} ∩ ker m_{i₀,B}`
    annihilates all `(A', B')`-bilinear parts; and when `3 ≤ |B'|`, a nonzero such `b*` exists. -/
theorem pure_B_ufd_confinement :
    ∀ (F : Type*) [Field F] (A' B' : Type*) [Fintype B'] [DecidableEq B']
      {ι : Type*} (I : Set ι), I.Nonempty →
      ∀ (ℓ_A m_A : ι → MvPolynomial A' F) (ℓ_B m_B : ι → MvPolynomial B' F),
      (∀ i ∈ I, (ℓ_B i).IsHomogeneous 1 ∧ (m_B i).IsHomogeneous 1) →
      ∀ (Q_B : MvPolynomial B' F), Q_B ≠ 0 →
      (∀ i ∈ I, ℓ_B i * m_B i = Q_B) →
      ∃ i₀ ∈ I,
        (∀ i ∈ I,
          (∃ c : F, c ≠ 0 ∧ ℓ_B i = c • ℓ_B i₀ ∧ m_B i = c⁻¹ • m_B i₀) ∨
          (∃ c : F, c ≠ 0 ∧ ℓ_B i = c • m_B i₀ ∧ m_B i = c⁻¹ • ℓ_B i₀)) ∧
        (∀ i ∈ I, ∀ b : B' → F,
          MvPolynomial.eval b (ℓ_B i₀) = 0 → MvPolynomial.eval b (m_B i₀) = 0 →
          MvPolynomial.eval b (ℓ_B i) = 0 ∧ MvPolynomial.eval b (m_B i) = 0 ∧
          MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y)))
            ((MvPolynomial.rename Sum.inl (ℓ_A i) + MvPolynomial.rename Sum.inr (ℓ_B i)) *
             (MvPolynomial.rename Sum.inl (m_A i) + MvPolynomial.rename Sum.inr (m_B i))) =
            ℓ_A i * m_A i) ∧
        (3 ≤ Fintype.card B' → ∃ b : B' → F, b ≠ 0 ∧
          ∀ i ∈ I, MvPolynomial.eval b (ℓ_B i) = 0 ∧ MvPolynomial.eval b (m_B i) = 0 ∧
            MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y)))
              ((MvPolynomial.rename Sum.inl (ℓ_A i) + MvPolynomial.rename Sum.inr (ℓ_B i)) *
               (MvPolynomial.rename Sum.inl (m_A i) + MvPolynomial.rename Sum.inr (m_B i))) =
              ℓ_A i * m_A i) := by
  intro F _ A' B' _ _ ι I hI ℓ_A m_A ℓ_B m_B hhomB Q_B hQB_ne hQB
  obtain ⟨i₀, hi₀⟩ := hI
  have hmult : ∀ i ∈ I,
      (∃ c : F, c ≠ 0 ∧ ℓ_B i = c • ℓ_B i₀ ∧ m_B i = c⁻¹ • m_B i₀) ∨
      (∃ c : F, c ≠ 0 ∧ ℓ_B i = c • m_B i₀ ∧ m_B i = c⁻¹ • ℓ_B i₀) := by
    intro i hi
    refine linear_mul_eq_ufd (hhomB i₀ hi₀).1 (hhomB i₀ hi₀).2 (hhomB i hi).1 (hhomB i hi).2 ?_ ?_
    · rw [hQB i₀ hi₀]; exact hQB_ne
    · rw [hQB i hi, hQB i₀ hi₀]
  have hann : ∀ i ∈ I, ∀ b : B' → F,
      MvPolynomial.eval b (ℓ_B i₀) = 0 → MvPolynomial.eval b (m_B i₀) = 0 →
      MvPolynomial.eval b (ℓ_B i) = 0 ∧ MvPolynomial.eval b (m_B i) = 0 ∧
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y)))
        ((MvPolynomial.rename Sum.inl (ℓ_A i) + MvPolynomial.rename Sum.inr (ℓ_B i)) *
         (MvPolynomial.rename Sum.inl (m_A i) + MvPolynomial.rename Sum.inr (m_B i))) =
        ℓ_A i * m_A i := by
    intro i hi b hb1 hb2
    have hℓm : MvPolynomial.eval b (ℓ_B i) = 0 ∧ MvPolynomial.eval b (m_B i) = 0 := by
      rcases hmult i hi with ⟨c, _, h1, h2⟩ | ⟨c, _, h1, h2⟩
      · rw [h1, h2]
        simp [Algebra.smul_def, hb1, hb2]
      · rw [h1, h2]
        simp [Algebra.smul_def, hb1, hb2]
    refine ⟨hℓm.1, hℓm.2, ?_⟩
    rw [map_mul, aeval_substB_linear, aeval_substB_linear, hℓm.1, hℓm.2, map_zero, add_zero, add_zero]
  refine ⟨i₀, hi₀, hmult, hann, ?_⟩
  intro hcard
  obtain ⟨b, hb_ne, hb1, hb2⟩ := exists_nonzero_common_ker_of_card_ge_three hcard
    (hhomB i₀ hi₀).1 (hhomB i₀ hi₀).2
  exact ⟨b, hb_ne, fun i hi => hann i hi b hb1 hb2⟩

end PureBUFDConfinement

/-! ## Section 3: Depth-2 Lower Bound `C_2 ≥ 6` Across All 5 Non-Trivial Orbits -/

section Depth2OrbitLowerBound

/-- Depth-2 quadratic span bound: every polynomial in `polys` lies in the `F`-span of
    `r` products `ℓ k * m k` of homogeneous degree-1 forms. -/
def QuadraticSpanBound (F V : Type*) [CommRing F] (polys : List (MvPolynomial V F)) (r : ℕ) :
    Prop :=
  ∃ ℓ m : Fin r → MvPolynomial V F,
    (∀ k, (ℓ k).IsHomogeneous 1 ∧ (m k).IsHomogeneous 1) ∧
    ∀ p ∈ polys, p ∈ Submodule.span F (Set.range fun k => ℓ k * m k)

private def fin7Split34 : Fin 7 ≃ Fin 3 ⊕ Fin 4 where
  toFun i := if h : i.val < 3 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 3, by omega⟩
  invFun v := match v with | Sum.inl a => Fin.castAdd 4 a | Sum.inr b => Fin.natAdd 3 b
  left_inv i := by
    by_cases h : i.val < 3
    · ext; simp [h]
    · ext; simp [h]; omega
  right_inv v := by
    rcases v with a | b
    · have ha := a.isLt; simp only [Fin.val_castAdd, dite_eq_left ha]
    · have hb := b.isLt; dsimp only; rw [dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)

private def fin7Split43 : Fin 7 ≃ Fin 4 ⊕ Fin 3 where
  toFun i := if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 4, by omega⟩
  invFun v := match v with | Sum.inl a => Fin.castAdd 3 a | Sum.inr b => Fin.natAdd 4 b
  left_inv i := by
    by_cases h : i.val < 4
    · ext; simp [h]
    · ext; simp [h]; omega
  right_inv v := by
    rcases v with a | b
    · have ha := a.isLt; simp only [Fin.val_castAdd, dite_eq_left ha]
    · have hb := b.isLt; dsimp only; rw [dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)

private noncomputable def linPartA {F A' B' : Type*} [CommRing F] [Fintype A'] [DecidableEq A']
    (ℓ : MvPolynomial (A' ⊕ B') F) : MvPolynomial A' F :=
  ∑ a : A', MvPolynomial.C (ℓ.coeff (Finsupp.single (Sum.inl a) 1)) * MvPolynomial.X a

private noncomputable def linPartB {F A' B' : Type*} [CommRing F] [Fintype B'] [DecidableEq B']
    (ℓ : MvPolynomial (A' ⊕ B') F) : MvPolynomial B' F :=
  ∑ b : B', MvPolynomial.C (ℓ.coeff (Finsupp.single (Sum.inr b) 1)) * MvPolynomial.X b

private lemma linPartA_isHomogeneous {F A' B' : Type*} [CommRing F] [Fintype A'] [DecidableEq A']
    (ℓ : MvPolynomial (A' ⊕ B') F) : (linPartA ℓ).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ 1 fun a _ => MvPolynomial.isHomogeneous_C_mul_X _ a

private lemma linPartB_isHomogeneous {F A' B' : Type*} [CommRing F] [Fintype B'] [DecidableEq B']
    (ℓ : MvPolynomial (A' ⊕ B') F) : (linPartB ℓ).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ 1 fun b _ => MvPolynomial.isHomogeneous_C_mul_X _ b

private lemma linPart_decomp {F A' B' : Type*} [CommRing F] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] {ℓ : MvPolynomial (A' ⊕ B') F}
    (hℓ : ℓ.IsHomogeneous 1) :
    ℓ = MvPolynomial.rename Sum.inl (linPartA ℓ) + MvPolynomial.rename Sum.inr (linPartB ℓ) := by
  have hc0 : ℓ.coeff 0 = 0 := hℓ.coeff_eq_zero (d := 0) (by simp)
  have hs := eq_C_add_sum_X_of_totalDegree_le_one hℓ.totalDegree_le
  rw [hc0, map_zero, zero_add] at hs
  conv_lhs => rw [hs]
  rw [Fintype.sum_sum_type]
  simp only [linPartA, linPartB, map_sum, map_mul, algHom_map_C, MvPolynomial.rename_X]

private noncomputable def setAZero {F A' B' : Type*} [CommRing F] :
    MvPolynomial (A' ⊕ B') F →ₐ[F] MvPolynomial B' F :=
  MvPolynomial.aeval (Sum.elim (fun _ => 0) MvPolynomial.X)

private noncomputable def setBZero {F A' B' : Type*} [CommRing F] :
    MvPolynomial (A' ⊕ B') F →ₐ[F] MvPolynomial A' F :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))

private lemma setAZero_rename_inr {F A' B' : Type*} [CommRing F] (q : MvPolynomial B' F) :
    setAZero (A' := A') (MvPolynomial.rename Sum.inr q) = q := by
  dsimp only [setAZero]
  rw [MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply q

private lemma setAZero_linPartA {F : Type*} (A' B' : Type*) [CommRing F] [Fintype A'] [DecidableEq A']
    (ℓ : MvPolynomial (A' ⊕ B') F) :
    setAZero (MvPolynomial.rename (Sum.inl : A' → A' ⊕ B') (linPartA ℓ)) = 0 := by
  simp [setAZero, linPartA, map_sum, map_mul]

private lemma setBZero_rename_inl {F A' B' : Type*} [CommRing F] (p : MvPolynomial A' F) :
    setBZero (B' := B') (MvPolynomial.rename Sum.inl p) = p := by
  dsimp only [setBZero]
  rw [MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply p

private lemma setBZero_linPartB {F : Type*} (A' B' : Type*) [CommRing F] [Fintype B'] [DecidableEq B']
    (ℓ : MvPolynomial (A' ⊕ B') F) :
    setBZero (MvPolynomial.rename (Sum.inr : B' → A' ⊕ B') (linPartB ℓ)) = 0 := by
  simp [setBZero, linPartB, map_sum, map_mul]

private noncomputable def dropPureA {F A' B' : Type*} [CommRing F] :
    MvPolynomial (A' ⊕ B') F →ₗ[F] MvPolynomial (A' ⊕ B') F :=
  LinearMap.id - (MvPolynomial.rename (R := F) Sum.inl).toLinearMap.comp setBZero.toLinearMap

private lemma isHomogeneous_smul {F V : Type*} [CommRing F] {n : ℕ} (c : F)
    {p : MvPolynomial V F} (hp : p.IsHomogeneous n) : (c • p).IsHomogeneous n := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact hp.C_mul c

open Classical in
private noncomputable def splitGateA {F A' B' : Type*} [CommRing F] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (ℓ m : MvPolynomial (A' ⊕ B') F) : MvPolynomial A' F :=
  if linPartB ℓ = 0 then linPartA ℓ else linPartA m

open Classical in
private noncomputable def splitGateB {F A' B' : Type*} [CommRing F] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (ℓ m : MvPolynomial (A' ⊕ B') F) : MvPolynomial B' F :=
  if linPartB ℓ = 0 then linPartB m else linPartB ℓ

private lemma splitGateA_isHomogeneous {F A' B' : Type*} [CommRing F] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (ℓ m : MvPolynomial (A' ⊕ B') F) :
    (splitGateA ℓ m).IsHomogeneous 1 := by
  dsimp only [splitGateA]
  split_ifs <;> exact linPartA_isHomogeneous _

private lemma splitGateB_isHomogeneous {F A' B' : Type*} [CommRing F] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (ℓ m : MvPolynomial (A' ⊕ B') F) :
    (splitGateB ℓ m).IsHomogeneous 1 := by
  dsimp only [splitGateB]
  split_ifs <;> exact linPartB_isHomogeneous _

open Classical in
private lemma dropPureA_of_pureB_zero {F A' B' : Type*} [CommRing F] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] {ℓ m : MvPolynomial (A' ⊕ B') F}
    (hℓ : ℓ.IsHomogeneous 1) (hm : m.IsHomogeneous 1)
    (hB : linPartB ℓ * linPartB m = 0) (_hne : IsDomain (MvPolynomial B' F)) :
    dropPureA (ℓ * m) = MvPolynomial.rename Sum.inl (splitGateA ℓ m) *
      MvPolynomial.rename Sum.inr (splitGateB ℓ m) := by
  rcases mul_eq_zero.mp hB with hℓB0 | hmB0
  · have hu : splitGateA ℓ m = linPartA ℓ := by dsimp only [splitGateA]; rw [ite_eq_left hℓB0]
    have hv : splitGateB ℓ m = linPartB m := by dsimp only [splitGateB]; rw [ite_eq_left hℓB0]
    have hℓ_eq : ℓ = MvPolynomial.rename Sum.inl (linPartA ℓ) := by
      conv_lhs => rw [linPart_decomp hℓ, hℓB0, map_zero, add_zero]
    have hm_eq : m = MvPolynomial.rename Sum.inl (linPartA m) + MvPolynomial.rename Sum.inr (linPartB m) :=
      linPart_decomp hm
    dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    conv_rhs => rw [hu, hv]
    conv_lhs => rw [hℓ_eq, hm_eq]
    rw [mul_add, map_add, map_mul, setBZero_rename_inl, setBZero_rename_inl,
      map_mul, setBZero_rename_inl, setBZero_linPartB A' B', mul_zero, add_zero,
      ← map_mul (MvPolynomial.rename Sum.inl), add_sub_cancel_left]
  · by_cases hℓB0 : linPartB ℓ = 0
    · have hu : splitGateA ℓ m = linPartA ℓ := by dsimp only [splitGateA]; rw [ite_eq_left hℓB0]
      have hv : splitGateB ℓ m = linPartB m := by dsimp only [splitGateB]; rw [ite_eq_left hℓB0]
      have hℓ_eq : ℓ = MvPolynomial.rename Sum.inl (linPartA ℓ) := by
        conv_lhs => rw [linPart_decomp hℓ, hℓB0, map_zero, add_zero]
      have hm_eq : m = MvPolynomial.rename Sum.inl (linPartA m) := by
        conv_lhs => rw [linPart_decomp hm, hmB0, map_zero, add_zero]
      dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply]
      conv_rhs => rw [hu, hv, hmB0, map_zero, mul_zero]
      conv_lhs => rw [hℓ_eq, hm_eq]
      rw [map_mul, setBZero_rename_inl, setBZero_rename_inl,
        ← map_mul (MvPolynomial.rename Sum.inl), sub_self]
    · have hu : splitGateA ℓ m = linPartA m := by dsimp only [splitGateA]; rw [ite_eq_right hℓB0]
      have hv : splitGateB ℓ m = linPartB ℓ := by dsimp only [splitGateB]; rw [ite_eq_right hℓB0]
      have hℓ_eq : ℓ = MvPolynomial.rename Sum.inl (linPartA ℓ) + MvPolynomial.rename Sum.inr (linPartB ℓ) :=
        linPart_decomp hℓ
      have hm_eq : m = MvPolynomial.rename Sum.inl (linPartA m) := by
        conv_lhs => rw [linPart_decomp hm, hmB0, map_zero, add_zero]
      dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply]
      conv_rhs => rw [hu, hv]
      conv_lhs => rw [hℓ_eq, hm_eq]
      rw [add_mul, map_add, map_mul, setBZero_rename_inl, setBZero_rename_inl,
        map_mul, setBZero_linPartB A' B', setBZero_rename_inl, zero_mul, add_zero,
        ← map_mul (MvPolynomial.rename Sum.inl), add_sub_cancel_left, mul_comm]

private lemma mem_span_singleton_of_finrank_le_one {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] (S : Submodule F M) [Module.Finite F S] (hdim : Module.finrank F S ≤ 1)
    {x₀ : M} (hx₀_mem : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∀ x ∈ S, ∃ r : F, x = r • x₀ := by
  have hle : Submodule.span F {x₀} ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀_mem)
  have h1 : Module.finrank F (Submodule.span F {x₀}) = 1 := finrank_span_singleton hx₀_ne
  have hS1 : Module.finrank F S = 1 := le_antisymm hdim (h1 ▸ Submodule.finrank_mono hle)
  have heq : Submodule.span F {x₀} = S := Submodule.eq_of_le_of_finrank_eq hle (h1.trans hS1.symm)
  intro x hx
  rw [← heq] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨r, rfl⟩

lemma fin5_kernel_rank_four_fact {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (Q : Fin 5 → M) (k₀ : Fin 5) (hk₀_ne : Q k₀ ≠ 0)
    (v : Fin 4 → Fin 5 → F) (hv_li : LinearIndependent F v)
    (hv0 : ∀ j : Fin 4, ∑ k : Fin 5, v j k • Q k = 0) :
    ∃ r : Fin 5 → F, r k₀ = 1 ∧ (∀ k : Fin 5, Q k = r k • Q k₀) ∧
      (∀ k : Fin 5, r k = 0 → ∃ d : Fin 4 → F, Pi.single k 1 = ∑ j : Fin 4, d j • v j) := by
  let Φ : (Fin 5 → F) →ₗ[F] M :=
    { toFun := fun w => ∑ k : Fin 5, w k • Q k
      map_add' := fun w₁ w₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
        RingHom.id_apply] }
  have hv_ker : ∀ j : Fin 4, v j ∈ LinearMap.ker Φ := fun j => hv0 j
  have hker_ge : 4 ≤ Module.finrank F (LinearMap.ker Φ) := by
    have hspan_le : Submodule.span F (Set.range v) ≤ LinearMap.ker Φ :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_ker)
    have h4 : Module.finrank F (Submodule.span F (Set.range v)) = 4 := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    exact h4 ▸ Submodule.finrank_mono hspan_le
  have hrk_null := LinearMap.finrank_range_add_finrank_ker Φ
  have hdom : Module.finrank F (Fin 5 → F) = 5 := Module.finrank_fintype_fun_eq_card F
  have hrng_le : Module.finrank F (LinearMap.range Φ) ≤ 1 := by omega
  have hΦ_single : ∀ i : Fin 5, Φ (Pi.single i 1) = Q i := fun i => by
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hk₀_mem : Q k₀ ∈ LinearMap.range Φ := ⟨Pi.single k₀ 1, hΦ_single k₀⟩
  have hr_ex : ∀ k : Fin 5, ∃ r : F, Q k = r • Q k₀ := fun k =>
    mem_span_singleton_of_finrank_le_one (LinearMap.range Φ) hrng_le hk₀_mem hk₀_ne (Q k)
      ⟨Pi.single k 1, hΦ_single k⟩
  choose r hr using hr_ex
  have hrk₀ : r k₀ = 1 := by
    have := hr k₀
    conv_lhs at this => rw [← one_smul F (Q k₀)]
    exact smul_left_injective F hk₀_ne this.symm
  let rDot : (Fin 5 → F) →ₗ[F] F :=
    { toFun := fun w => ∑ k : Fin 5, r k * w k
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.mul_sum, mul_left_comm] }
  have hrDot_ne : rDot ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f => f (Pi.single k₀ 1)) h0
    dsimp only [rDot, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h1
    rw [Finset.sum_eq_single k₀] at h1
    · simp [hrk₀] at h1
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hrDot_rng : Module.finrank F (LinearMap.range rDot) = 1 := by
    refine le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_self F)) ?_
    have hne_bot : LinearMap.range rDot ≠ ⊥ := fun hbot => hrDot_ne (LinearMap.range_eq_bot.mp hbot)
    by_contra hlt
    have hz : Module.finrank F (LinearMap.range rDot) = 0 := by omega
    exact hne_bot (Submodule.finrank_eq_zero.mp hz)
  have hrDot_ker_dim : Module.finrank F (LinearMap.ker rDot) = 4 := by
    have := LinearMap.finrank_range_add_finrank_ker rDot
    omega
  have hv_rDot : ∀ j : Fin 4, v j ∈ LinearMap.ker rDot := fun j => by
    rw [LinearMap.mem_ker]
    have hsum : (∑ k : Fin 5, r k * v j k) • Q k₀ = 0 := by
      rw [Finset.sum_smul]
      calc ∑ k : Fin 5, (r k * v j k) • Q k₀
          = ∑ k : Fin 5, v j k • (r k • Q k₀) := by
              refine Finset.sum_congr rfl fun k _ => by rw [mul_comm, smul_smul]
        _ = ∑ k : Fin 5, v j k • Q k := by simp_rw [← hr]
        _ = 0 := hv0 j
    exact (smul_eq_zero.mp hsum).resolve_right hk₀_ne
  have hspan_eq_ker : Submodule.span F (Set.range v) = LinearMap.ker rDot :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_rDot))
      (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, hrDot_ker_dim])
  refine ⟨r, hrk₀, hr, fun k hrk0 => ?_⟩
  have he_ker : Pi.single k (1 : F) ∈ LinearMap.ker rDot := by
    rw [LinearMap.mem_ker]
    dsimp only [rDot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · simp [hrk0]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  have he_span : Pi.single k (1 : F) ∈ Submodule.span F { v j | j : Fin 4 } :=
    hspan_eq_ker ▸ he_ker
  exact span_range_eq_univ_sum v he_span

lemma orbit_linearIndependent :
    ∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      ∀ orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
        LinearIndependent F (orbitFun F orb) := by
  intro F _ h2 orb horb
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with rfl | rfl | rfl | rfl | rfl
  · have h0 := orbit_no_rank2 F h2 .orbit2 (by simp) g 0 0
      (MvPolynomial.isHomogeneous_zero _ _ 1) (MvPolynomial.isHomogeneous_zero _ _ 1)
      (by simpa using hg)
    exact fun k => congrFun h0 k
  · have h023 := orbit3a_unique_rank2_line F g 0 0
      (MvPolynomial.isHomogeneous_zero _ _ 1) (MvPolynomial.isHomogeneous_zero _ _ 1)
      (by simpa using hg)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 7) F =>
      p.coeff (Finsupp.single 0 1 + Finsupp.single 5 1)) hg
    have h05 : (orbitFun F .orbit3a 1).coeff (Finsupp.single 0 1 + Finsupp.single 5 1) = 1 := by
      simp [orbitFun, coeff_X_mul_X_fin7, Fin.reduceEq]
    have hg1 : g 1 = 0 := by
      rw [Fin.sum_univ_four] at hcoeff
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
        smul_eq_mul, h023.1, h023.2.1, h023.2.2, zero_mul, zero_add, add_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, h05, mul_one] at hcoeff
      exact hcoeff
    intro k; fin_cases k
    · exact h023.1
    · exact hg1
    · exact h023.2.1
    · exact h023.2.2
  · have h0 := orbit_no_rank2 F h2 .orbit3b (by simp) g 0 0
      (MvPolynomial.isHomogeneous_zero _ _ 1) (MvPolynomial.isHomogeneous_zero _ _ 1)
      (by simpa using hg)
    exact fun k => congrFun h0 k
  · have h0 := orbit_no_rank2 F h2 .orbit4 (by simp) g 0 0
      (MvPolynomial.isHomogeneous_zero _ _ 1) (MvPolynomial.isHomogeneous_zero _ _ 1)
      (by simpa using hg)
    exact fun k => congrFun h0 k
  · have h0 := orbit_no_rank2 F h2 .orbit5 (by simp) g 0 0
      (MvPolynomial.isHomogeneous_zero _ _ 1) (MvPolynomial.isHomogeneous_zero _ _ 1)
      (by simpa using hg)
    exact fun k => congrFun h0 k

private lemma c2_five_pureB_dichotomy {F A' B' : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    (hcardB : 3 ≤ Fintype.card B') (e : Fin 7 ≃ A' ⊕ B')
    (orb : M2Orbit) (horb : orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit))
    (hAZ : ∀ j : Fin 4, setAZero (MvPolynomial.rename e (orbitFun F orb j)) = 0)
    (ℓ m : Fin 5 → MvPolynomial (Fin 7) F)
    (hℓm : ∀ k, (ℓ k).IsHomogeneous 1 ∧ (m k).IsHomogeneous 1)
    (hspan : ∀ j : Fin 4, orbitFun F orb j ∈ Submodule.span F (Set.range fun k => ℓ k * m k)) :
    (∀ k : Fin 5,
      linPartB (MvPolynomial.rename e (ℓ k)) * linPartB (MvPolynomial.rename e (m k)) = 0) ∨
    (∃ b : B' → F, b ≠ 0 ∧
      (orb ≠ .orbit3a → ∀ j : Fin 4,
        MvPolynomial.homogeneousComponent 1
          (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y)))
            (MvPolynomial.rename e (orbitFun F orb j))) = 0) ∧
      (orb = .orbit3a → ∃ d₁ : Fin 4 → F, ∀ j : Fin 4,
        MvPolynomial.homogeneousComponent 1
          (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y)))
            (MvPolynomial.rename e (orbitFun F orb j))) =
        d₁ j • MvPolynomial.homogeneousComponent 1
          (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun y => MvPolynomial.C (b y)))
            (MvPolynomial.rename e (orbitFun F .orbit3a 1))))) := by
  classical
  let ℓ' : Fin 5 → MvPolynomial (A' ⊕ B') F := fun k => MvPolynomial.rename e (ℓ k)
  let m' : Fin 5 → MvPolynomial (A' ⊕ B') F := fun k => MvPolynomial.rename e (m k)
  have hℓ' : ∀ k, (ℓ' k).IsHomogeneous 1 := fun k => (hℓm k).1.rename_isHomogeneous
  have hm' : ∀ k, (m' k).IsHomogeneous 1 := fun k => (hℓm k).2.rename_isHomogeneous
  let g : Fin 5 → MvPolynomial (A' ⊕ B') F := fun k => ℓ' k * m' k
  let T' : Fin 4 → MvPolynomial (A' ⊕ B') F := fun j => MvPolynomial.rename e (orbitFun F orb j)
  have hv : ∀ j : Fin 4, ∃ v : Fin 5 → F, T' j = ∑ k : Fin 5, v k • g k := by
    intro j
    obtain ⟨v, hv⟩ := span_range_eq_univ_sum (fun k => ℓ k * m k) (hspan j)
    refine ⟨v, ?_⟩
    dsimp only [T', g, ℓ', m']
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_mul]
  choose v hv using hv
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hT0 : ∑ j : Fin 4, c j • T' j = 0 := by
      calc ∑ j : Fin 4, c j • T' j
          = ∑ j : Fin 4, c j • ∑ k : Fin 5, v j k • g k := by simp_rw [hv]
        _ = ∑ k : Fin 5, (∑ j : Fin 4, c j * v j k) • g k := by
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_smul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hck := congrFun hc k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
            rw [hck, zero_smul]
    have hT0' : MvPolynomial.rename e (∑ j : Fin 4, c j • orbitFun F orb j) = 0 := by
      simpa [T', map_sum, map_smul] using hT0
    have hsum0 : ∑ j : Fin 4, c j • orbitFun F orb j = 0 :=
      MvPolynomial.rename_injective e e.injective (by simpa using hT0')
    exact Fintype.linearIndependent_iff.mp (orbit_linearIndependent F h2 orb horb) c hsum0
  let Q : Fin 5 → MvPolynomial B' F := fun k => linPartB (ℓ' k) * linPartB (m' k)
  by_cases hQ_all : ∀ k : Fin 5, Q k = 0
  · exact Or.inl hQ_all
  · push Not at hQ_all
    obtain ⟨k₀, hk₀_ne⟩ := hQ_all
    right
    have hQ_eq_setA : ∀ k : Fin 5, setAZero (g k) = Q k := fun k => by
      dsimp only [g, Q]
      conv_lhs => rw [linPart_decomp (hℓ' k), linPart_decomp (hm' k)]
      rw [map_mul, map_add, map_add, setAZero_linPartA A' B', setAZero_linPartA A' B',
        setAZero_rename_inr, setAZero_rename_inr, zero_add, zero_add]
    have hv0 : ∀ j : Fin 4, ∑ k : Fin 5, v j k • Q k = 0 := fun j => by
      calc ∑ k : Fin 5, v j k • Q k = ∑ k : Fin 5, v j k • setAZero (g k) := by simp_rw [hQ_eq_setA]
        _ = setAZero (∑ k : Fin 5, v j k • g k) := by rw [map_sum]; simp_rw [map_smul]
        _ = setAZero (T' j) := by rw [← hv j]
        _ = 0 := hAZ j
    obtain ⟨r, hrk₀, hr, hr_zero⟩ := fin5_kernel_rank_four_fact Q k₀ hk₀_ne v hv_li hv0
    let I : Set (Fin 5) := { k | r k ≠ 0 }
    have hI_ne : I.Nonempty := ⟨k₀, by simp [I, hrk₀]⟩
    let ℓ_A : Fin 5 → MvPolynomial A' F := fun k => (r k)⁻¹ • linPartA (ℓ' k)
    let m_A : Fin 5 → MvPolynomial A' F := fun k => linPartA (m' k)
    let ℓ_B : Fin 5 → MvPolynomial B' F := fun k => (r k)⁻¹ • linPartB (ℓ' k)
    let m_B : Fin 5 → MvPolynomial B' F := fun k => linPartB (m' k)
    have hhomB : ∀ k ∈ I, (ℓ_B k).IsHomogeneous 1 ∧ (m_B k).IsHomogeneous 1 := fun k _ =>
      ⟨isHomogeneous_smul _ (linPartB_isHomogeneous (ℓ' k)), linPartB_isHomogeneous (m' k)⟩
    have hQB : ∀ k ∈ I, ℓ_B k * m_B k = Q k₀ := fun k (hk : r k ≠ 0) => by
      dsimp only [ℓ_B, m_B]
      rw [smul_mul_assoc]
      change (r k)⁻¹ • Q k = Q k₀
      rw [hr k, smul_smul, inv_mul_cancel₀ hk, one_smul]
    obtain ⟨_, _, _, _, hB_ex⟩ := pure_B_ufd_confinement F A' B' I hI_ne ℓ_A m_A ℓ_B m_B hhomB (Q k₀)
      hk₀_ne hQB
    obtain ⟨b, hb_ne, hb_ann⟩ := hB_ex hcardB
    let ev := MvPolynomial.aeval (R := F) (Sum.elim (MvPolynomial.X (σ := A')) (fun y => MvPolynomial.C (b y)))
    have hev_in_I : ∀ k ∈ I, (ev (g k)).IsHomogeneous 2 := fun k (hk : r k ≠ 0) => by
      have hgk_eq : g k = r k • ((MvPolynomial.rename Sum.inl (ℓ_A k) + MvPolynomial.rename Sum.inr (ℓ_B k)) *
          (MvPolynomial.rename Sum.inl (m_A k) + MvPolynomial.rename Sum.inr (m_B k))) := by
        dsimp only [g, ℓ_A, ℓ_B, m_A, m_B]
        conv_lhs => rw [linPart_decomp (hℓ' k), linPart_decomp (hm' k)]
        symm
        rw [map_smul, map_smul, ← smul_add, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hk, one_smul]
      rw [hgk_eq, map_smul, (hb_ann k hk).2.2]
      exact isHomogeneous_smul _
        ((isHomogeneous_smul _ (linPartA_isHomogeneous (ℓ' k))).mul (linPartA_isHomogeneous (m' k)))
    have hev_I_hom1 : ∀ k ∈ I, MvPolynomial.homogeneousComponent 1 (ev (g k)) = 0 := fun k hk =>
      (MvPolynomial.homogeneousComponent_of_mem (hev_in_I k hk)).trans (ite_eq_right (by decide))
    have hg_not_I : ∀ k : Fin 5, k ∉ I → ∃ d : Fin 4 → F,
        g k = ∑ j : Fin 4, d j • T' j ∧ ℓ k * m k = ∑ j : Fin 4, d j • orbitFun F orb j := by
      intro k hk
      have hrk0 : r k = 0 := by simpa [I] using hk
      obtain ⟨d, hd⟩ := hr_zero k hrk0
      have hgk : g k = ∑ j : Fin 4, d j • T' j := by
        have hk_single : g k = ∑ i : Fin 5, ((Pi.single k (1 : F) : Fin 5 → F) i) • g i := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ k) h
        have h_eq : (Pi.single k (1 : F) : Fin 5 → F) = ∑ j : Fin 4, d j • v j := hd
        calc g k = ∑ i : Fin 5, ((Pi.single k (1 : F) : Fin 5 → F) i) • g i := hk_single
          _ = ∑ i : Fin 5, (∑ j : Fin 4, d j • v j) i • g i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [congrFun h_eq i]
          _ = ∑ j : Fin 4, d j • ∑ i : Fin 5, v j i • g i := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
                Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
          _ = ∑ j : Fin 4, d j • T' j := by simp_rw [hv]
      have hlm : ℓ k * m k = ∑ j : Fin 4, d j • orbitFun F orb j := by
        apply MvPolynomial.rename_injective e e.injective
        simpa [g, T', ℓ', m', map_mul, map_sum, map_smul] using hgk
      exact ⟨d, hgk, hlm⟩
    refine ⟨b, hb_ne, ?_, ?_⟩
    · intro hne3a j
      have hnot3a : ∀ k : Fin 5, k ∉ I → g k = 0 := fun k hk => by
        obtain ⟨d, hgk, hlm⟩ := hg_not_I k hk
        have hd0 : d = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
          rcases horb with rfl | rfl | rfl | rfl | rfl
          · exact orbit_no_rank2 F h2 .orbit2 (by simp) d (ℓ k) (m k) (hℓm k).1 (hℓm k).2 hlm.symm
          · exact absurd rfl hne3a
          · exact orbit_no_rank2 F h2 .orbit3b (by simp) d (ℓ k) (m k) (hℓm k).1 (hℓm k).2 hlm.symm
          · exact orbit_no_rank2 F h2 .orbit4 (by simp) d (ℓ k) (m k) (hℓm k).1 (hℓm k).2 hlm.symm
          · exact orbit_no_rank2 F h2 .orbit5 (by simp) d (ℓ k) (m k) (hℓm k).1 (hℓm k).2 hlm.symm
        rw [hgk, hd0]
        simp
      change MvPolynomial.homogeneousComponent 1 (ev (T' j)) = 0
      rw [hv j, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, map_smul]
      by_cases hk : k ∈ I
      · rw [hev_I_hom1 k hk, smul_zero]
      · rw [hnot3a k hk, map_zero, map_zero, smul_zero]
    · intro horb3a
      subst horb3a
      have hc_not_I : ∀ k : Fin 5, k ∉ I → ∃ c₁ : F,
          MvPolynomial.homogeneousComponent 1 (ev (g k)) =
            c₁ • MvPolynomial.homogeneousComponent 1
              (ev (MvPolynomial.rename e (orbitFun F .orbit3a 1))) := fun k hk => by
        obtain ⟨d, hgk, hlm⟩ := hg_not_I k hk
        have h023 := orbit3a_unique_rank2_line F d (ℓ k) (m k) (hℓm k).1 (hℓm k).2 hlm.symm
        refine ⟨d 1, ?_⟩
        rw [hgk, Fin.sum_univ_four, h023.1, h023.2.1, h023.2.2]
        simp [T']
      have hex_c : ∀ k : Fin 5, ∃ c₁ : F,
          MvPolynomial.homogeneousComponent 1 (ev (g k)) =
            c₁ • MvPolynomial.homogeneousComponent 1
              (ev (MvPolynomial.rename e (orbitFun F .orbit3a 1))) := fun k => by
        by_cases hk : k ∈ I
        · exact ⟨0, by rw [hev_I_hom1 k hk, zero_smul]⟩
        · exact hc_not_I k hk
      choose c₁ hc₁ using hex_c
      refine ⟨fun j => ∑ k : Fin 5, v j k * c₁ k, fun j => ?_⟩
      change MvPolynomial.homogeneousComponent 1 (ev (T' j)) = _
      rw [hv j, map_sum, map_sum]
      simp_rw [map_smul, hc₁, smul_smul]
      rw [← Finset.sum_smul]

private def perm3a5 : Fin 7 ≃ Fin 7 where
  toFun i := match i.val with
    | 0 => 4 | 1 => 6 | 2 => 5 | 3 => 0 | 4 => 2 | 5 => 1 | _ => 3
  invFun i := match i.val with
    | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 6 | 4 => 0 | 5 => 2 | _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def perm3b4 : Fin 7 ≃ Fin 7 where
  toFun i := match i.val with
    | 0 => 6 | 1 => 4 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 0
  invFun i := match i.val with
    | 0 => 6 | 1 => 4 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma mem_span_affineSet_of_totalDegree_le_one {F V : Type*} [CommRing F]
    [Fintype V] [DecidableEq V] {p : MvPolynomial V F} (hp : p.totalDegree ≤ 1) :
    p ∈ Submodule.span F (affineSet F V) := by
  rw [eq_C_add_sum_X_of_totalDegree_le_one hp]
  refine Submodule.add_mem _ (C_mem_span_affineSet _) (Submodule.sum_mem _ fun v _ => ?_)
  rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (X_mem_span_affineSet v)

private lemma false_of_orbit1_rank5 {F : Type*} [Field F] (u v : Fin 5 → MvPolynomial (Fin 7) F)
    (hdeg : ∀ k : Fin 5, (u k).totalDegree ≤ 1 ∧ (v k).totalDegree ≤ 1)
    (hspan : ∀ j : Fin 4, orbitFun F .orbit1 j ∈ Submodule.span F (Set.range fun k => u k * v k)) :
    False := by
  let S : CircuitSeq F (Fin 7) 5 :=
    { q := fun k => u k * v k
      factors := fun k => [u k, v k]
      q_eq := fun k => by simp
      factors_mem := fun k w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Submodule.span_mono Set.subset_union_left
            (mem_span_affineSet_of_totalDegree_le_one (hdeg k).1)
        · exact Submodule.span_mono Set.subset_union_left
            (mem_span_affineSet_of_totalDegree_le_one (hdeg k).2) }
  have hcomp : S.computes (orbitPolys F .orbit1) := by
    intro f hf
    rw [orbitPolys_eq_orbitFun] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Submodule.span_mono Set.subset_union_right (hspan 0)
    · exact Submodule.span_mono Set.subset_union_right (hspan 1)
    · exact Submodule.span_mono Set.subset_union_right (hspan 2)
    · exact Submodule.span_mono Set.subset_union_right (hspan 3)
  obtain ⟨C, hC_pc, hC_comp⟩ := S.toArithCircuit (orbitPolys F .orbit1) hcomp
  have h6 := orbit1_unbounded_fanin_lb F C hC_comp
  omega

private lemma coeff_homogeneousComponent_one_single {F V : Type*} [CommRing F]
    (p : MvPolynomial V F) (a : V) :
    (MvPolynomial.homogeneousComponent 1 p).coeff (Finsupp.single a 1) =
      p.coeff (Finsupp.single a 1) := by
  rw [MvPolynomial.coeff_homogeneousComponent]
  simp

private lemma coeff_C_mul_X_single {F V : Type*} [CommRing F] [DecidableEq V]
    (c : F) (a b : V) :
    (MvPolynomial.C c * MvPolynomial.X a : MvPolynomial V F).coeff (Finsupp.single b 1) =
      if a = b then c else 0 := by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases h : a = b
  · subst h; simp
  · have hne : (Finsupp.single a 1 : V →₀ ℕ) ≠ Finsupp.single b 1 :=
      mt (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h
    split_ifs with h1 <;> first | exact absurd h1 hne | simp

private lemma coeff_X_mul_C_single {F V : Type*} [CommRing F] [DecidableEq V]
    (a b : V) (c : F) :
    (MvPolynomial.X a * MvPolynomial.C c : MvPolynomial V F).coeff (Finsupp.single b 1) =
      if a = b then c else 0 := by
  rw [mul_comm, coeff_C_mul_X_single]

private lemma coeff_X_mul_X_single {F V : Type*} [CommRing F] [DecidableEq V]
    (a b c : V) :
    (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial V F).coeff (Finsupp.single c 1) = 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have hs := congrArg (fun d : V →₀ ℕ => d.sum fun _ k => k) h
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hs
    simp only [Finsupp.sum_single_index] at hs
    omega
  · rfl

private lemma isHomogeneous_part_var_bound_34 {F : Type*} [CommRing F]
    (u : MvPolynomial (Fin 3) F) (v : MvPolynomial (Fin 4) F) :
    (∀ i : Fin 7, 3 ≤ i.val →
      (MvPolynomial.rename (fin7Split34.symm ∘ Sum.inl) u).coeff (Finsupp.single i 1) = 0) ∧
    (∀ i : Fin 7, i.val < 3 →
      (MvPolynomial.rename (fin7Split34.symm ∘ Sum.inr) v).coeff (Finsupp.single i 1) = 0) := by
  constructor
  · intro i hi
    rw [MvPolynomial.coeff_rename_eq_zero]
    intro d hdi
    exfalso
    have hin : i ∉ Set.range (fin7Split34.symm ∘ Sum.inl) := by
      rintro ⟨x, hx⟩
      have hval : (Fin.castAdd 4 x).val = i.val := congrArg Fin.val hx
      have hxlt : x.val < 3 := x.isLt
      simp only [Fin.val_castAdd] at hval
      omega
    have h0' : (Finsupp.mapDomain (fin7Split34.symm ∘ Sum.inl) d) i = 0 :=
      Finsupp.mapDomain_of_notMem_range d i hin
    rw [hdi, Finsupp.single_eq_same] at h0'
    omega
  · intro i hi
    rw [MvPolynomial.coeff_rename_eq_zero]
    intro d hdi
    exfalso
    have hin : i ∉ Set.range (fin7Split34.symm ∘ Sum.inr) := by
      rintro ⟨y, hy⟩
      have hval : (Fin.natAdd 3 y).val = i.val := congrArg Fin.val hy
      simp only [Fin.val_natAdd] at hval
      omega
    have h0' : (Finsupp.mapDomain (fin7Split34.symm ∘ Sum.inr) d) i = 0 :=
      Finsupp.mapDomain_of_notMem_range d i hin
    rw [hdi, Finsupp.single_eq_same] at h0'
    omega

private lemma isHomogeneous_part_var_bound_5 {F : Type*} [CommRing F]
    (u : MvPolynomial (Fin 4) F) (v : MvPolynomial (Fin 3) F) :
    (∀ i : Fin 7, 3 ≤ i.val →
      (MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inr) v).coeff
        (Finsupp.single i 1) = 0) ∧
    (∀ i : Fin 7, i.val < 3 →
      (MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inl) u).coeff
        (Finsupp.single i 1) = 0) := by
  constructor
  · intro i hi
    rw [MvPolynomial.coeff_rename_eq_zero]
    intro d hdi
    exfalso
    have hin : i ∉ Set.range (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inr) := by
      rintro ⟨y, hy⟩
      have hlt : ((perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inr) y).val < 3 := by
        fin_cases y <;> simp [perm3a5, fin7Split43]
      have hval : ((perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inr) y).val = i.val := congrArg Fin.val hy
      omega
    have h0' : (Finsupp.mapDomain (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inr) d) i = 0 :=
      Finsupp.mapDomain_of_notMem_range d i hin
    rw [hdi, Finsupp.single_eq_same] at h0'
    omega
  · intro i hi
    rw [MvPolynomial.coeff_rename_eq_zero]
    intro d hdi
    exfalso
    have hin : i ∉ Set.range (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inl) := by
      rintro ⟨x, hx⟩
      have hge : 3 ≤ ((perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inl) x).val := by
        fin_cases x <;> simp [perm3a5, fin7Split43]
      have hval : ((perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inl) x).val = i.val := congrArg Fin.val hx
      omega
    have h0' : (Finsupp.mapDomain (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inl) d) i = 0 :=
      Finsupp.mapDomain_of_notMem_range d i hin
    rw [hdi, Finsupp.single_eq_same] at h0'
    omega

/-- **Depth-2 Lower Bound `C_2 ≥ 6`** across ALL five non-trivial `M_2` hyperplane orbits
    over EVERY field `F` with `(2 : F) ≠ 0`. -/
theorem orbit_c2_ge_six :
    ∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      ∀ orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
        ¬ QuadraticSpanBound F (Fin 7) (orbitPolys F orb) 5 := by
  intro F _ h2 orb horb ⟨ℓ, m, hℓm, hspan_list⟩
  have hspan : ∀ j : Fin 4, orbitFun F orb j ∈ Submodule.span F (Set.range fun k => ℓ k * m k) := by
    intro j
    apply hspan_list
    rw [orbitPolys_eq_orbitFun]
    fin_cases j <;> simp
  have hAZ34 : ∀ j : Fin 4, setAZero (MvPolynomial.rename fin7Split34 (orbitFun F .orbit2 j)) = 0 := by
    intro j
    fin_cases j <;> simp [orbitFun, setAZero, fin7Split34]
  have hAZ43 : ∀ o ∈ ([M2Orbit.orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
      ∀ j : Fin 4, setAZero (MvPolynomial.rename fin7Split43 (orbitFun F o j)) = 0 := by
    intro o ho j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> fin_cases j <;>
      simp [orbitFun, setAZero, fin7Split43]
  have hdrop_span : ∀ {A' B' : Type} [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
      (e : Fin 7 ≃ A' ⊕ B')
      (hQ0 : ∀ k : Fin 5, linPartB (MvPolynomial.rename e (ℓ k)) * linPartB (MvPolynomial.rename e (m k)) = 0)
      (j : Fin 4),
      dropPureA (MvPolynomial.rename e (orbitFun F orb j)) ∈
        Submodule.span F (Set.range fun k : Fin 5 =>
          MvPolynomial.rename Sum.inl (splitGateA (MvPolynomial.rename e (ℓ k)) (MvPolynomial.rename e (m k))) *
          MvPolynomial.rename Sum.inr (splitGateB (MvPolynomial.rename e (ℓ k)) (MvPolynomial.rename e (m k)))) := by
    intro A' B' _ _ _ _ e hQ0 j
    have hmap : dropPureA (MvPolynomial.rename e (orbitFun F orb j)) ∈
        Submodule.map (dropPureA.comp (MvPolynomial.rename (R := F) e).toLinearMap)
          (Submodule.span F (Set.range fun k => ℓ k * m k)) :=
      Submodule.mem_map_of_mem (hspan j)
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨k, ?_⟩
    dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [map_mul]
    exact (dropPureA_of_pureB_zero ((hℓm k).1.rename_isHomogeneous)
      ((hℓm k).2.rename_isHomogeneous) (hQ0 k) inferInstance).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with rfl | rfl | rfl | rfl | rfl
  · rcases c2_five_pureB_dichotomy h2 (by simp) fin7Split34 .orbit2 (by simp) hAZ34 ℓ m hℓm hspan with
        hQ0 | ⟨b, hb_ne, hhom1, _⟩
    · have hu_all : ∀ j : Fin 4, orbitFun F .orbit2 j ∈
          Submodule.span F (Set.range fun k : Fin 5 =>
            MvPolynomial.rename (fin7Split34.symm ∘ Sum.inl)
              (splitGateA (MvPolynomial.rename fin7Split34 (ℓ k)) (MvPolynomial.rename fin7Split34 (m k))) *
            MvPolynomial.rename (fin7Split34.symm ∘ Sum.inr)
              (splitGateB (MvPolynomial.rename fin7Split34 (ℓ k)) (MvPolynomial.rename fin7Split34 (m k)))) := by
        intro j
        have hd := hdrop_span fin7Split34 hQ0 j
        have hself : MvPolynomial.rename fin7Split34.symm
            (dropPureA (MvPolynomial.rename fin7Split34 (orbitFun F .orbit2 j))) =
            orbitFun F .orbit2 j := by
          have hbz : setBZero (MvPolynomial.rename fin7Split34 (orbitFun F .orbit2 j)) = 0 := by
            fin_cases j <;> simp [orbitFun, setBZero, fin7Split34]
          dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply]
          rw [hbz, map_zero, sub_zero, MvPolynomial.rename_rename]
          simp
        have hmap := Submodule.mem_map_of_mem (f := (MvPolynomial.rename (R := F) fin7Split34.symm).toLinearMap) hd
        rw [AlgHom.toLinearMap_apply, hself, Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨k, ?_⟩
        rw [AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      have h6 := orbit2_bilinear_rank_ge_six F 5 _ _
        (fun k => ⟨(splitGateA_isHomogeneous _ _).rename_isHomogeneous,
          (isHomogeneous_part_var_bound_34
            (splitGateA (MvPolynomial.rename fin7Split34 (ℓ k)) (MvPolynomial.rename fin7Split34 (m k)))
            (splitGateB (MvPolynomial.rename fin7Split34 (ℓ k)) (MvPolynomial.rename fin7Split34 (m k)))).1⟩)
        (fun k => ⟨(splitGateB_isHomogeneous _ _).rename_isHomogeneous,
          (isHomogeneous_part_var_bound_34
            (splitGateA (MvPolynomial.rename fin7Split34 (ℓ k)) (MvPolynomial.rename fin7Split34 (m k)))
            (splitGateB (MvPolynomial.rename fin7Split34 (ℓ k)) (MvPolynomial.rename fin7Split34 (m k)))).2⟩)
        hu_all
      omega
    · have h0 := hhom1 (by decide) 0
      have h1 := hhom1 (by decide) 1
      have hc0 := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff (Finsupp.single 0 1)) h0
      have hc1 := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff (Finsupp.single 1 1)) h0
      have hc2 := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff (Finsupp.single 0 1)) h1
      have hc3 := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff (Finsupp.single 1 1)) h1
      simp only [coeff_homogeneousComponent_one_single, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at hc0 hc1 hc2 hc3
      have hb0 : b 0 = 0 := by
        simpa [orbitFun, fin7Split34, coeff_X_mul_C_single, coeff_C_mul_X_single] using hc0
      have hb2 : b 2 = 0 := by
        simpa [orbitFun, fin7Split34, coeff_X_mul_C_single, coeff_C_mul_X_single] using hc1
      have hb1 : b 1 = 0 := by
        simpa [orbitFun, fin7Split34, coeff_X_mul_C_single, coeff_C_mul_X_single] using hc2
      have hb3 : b 3 = 0 := by
        simpa [orbitFun, fin7Split34, coeff_X_mul_C_single, coeff_C_mul_X_single] using hc3
      apply hb_ne
      ext x; fin_cases x <;> assumption
  · rcases c2_five_pureB_dichotomy h2 (by simp) fin7Split43 .orbit3a (by simp) (hAZ43 .orbit3a (by simp))
        ℓ m hℓm hspan with hQ0 | ⟨b, hb_ne, _, h3a⟩
    · have hu_all : ∀ j : Fin 4, orbitFun F .orbit1 j ∈
          Submodule.span F (Set.range fun k : Fin 5 =>
            MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inl)
              (splitGateA (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k))) *
            MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inr)
              (splitGateB (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))) := by
        intro j
        let j' : Fin 4 := match j with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
        have hd := hdrop_span fin7Split43 hQ0 j'
        have heq : MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm)
            (dropPureA (MvPolynomial.rename fin7Split43 (orbitFun F .orbit3a j'))) =
            orbitFun F .orbit1 j := by
          dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply]
          fin_cases j <;> simp [j', orbitFun, perm3a5, fin7Split43, setBZero] <;> ring
        have hmap := Submodule.mem_map_of_mem (f := (MvPolynomial.rename (R := F) (perm3a5.symm ∘ fin7Split43.symm)).toLinearMap) hd
        rw [AlgHom.toLinearMap_apply, heq, Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨k, ?_⟩
        rw [AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
        rfl
      exact false_of_orbit1_rank5 _ _ (fun k => ⟨((splitGateA_isHomogeneous _ _).rename_isHomogeneous).totalDegree_le,
        ((splitGateB_isHomogeneous _ _).rename_isHomogeneous).totalDegree_le⟩) hu_all
    · obtain ⟨d₁, hd₁⟩ := h3a rfl
      have h1_c2 : (MvPolynomial.homogeneousComponent 1
          (MvPolynomial.aeval (Sum.elim (MvPolynomial.X (σ := Fin 4)) (fun y => MvPolynomial.C (b y)))
            (MvPolynomial.rename fin7Split43 (orbitFun F .orbit3a 1)))).coeff (Finsupp.single 2 1) = 0 := by
        rw [coeff_homogeneousComponent_one_single]
        simp [orbitFun, fin7Split43, coeff_X_mul_C_single, coeff_X_mul_X_single]
      have h1_c3 : (MvPolynomial.homogeneousComponent 1
          (MvPolynomial.aeval (Sum.elim (MvPolynomial.X (σ := Fin 4)) (fun y => MvPolynomial.C (b y)))
            (MvPolynomial.rename fin7Split43 (orbitFun F .orbit3a 1)))).coeff (Finsupp.single 3 1) = 0 := by
        rw [coeff_homogeneousComponent_one_single]
        simp [orbitFun, fin7Split43, coeff_X_mul_C_single, coeff_X_mul_X_single]
      have h2_c2 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 2 1)) (hd₁ 2)
      have h2_c3 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 3 1)) (hd₁ 2)
      have h3_c2 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 2 1)) (hd₁ 3)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, h1_c2, mul_zero, coeff_homogeneousComponent_one_single] at h2_c2
      rw [MvPolynomial.coeff_smul, smul_eq_mul, h1_c3, mul_zero, coeff_homogeneousComponent_one_single] at h2_c3
      rw [MvPolynomial.coeff_smul, smul_eq_mul, h1_c2, mul_zero, coeff_homogeneousComponent_one_single] at h3_c2
      have hb0 : b 0 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using h2_c2
      have hb2 : b 2 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using h2_c3
      have hb1 : b 1 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using h3_c2
      apply hb_ne
      ext x; fin_cases x <;> assumption
  · rcases c2_five_pureB_dichotomy h2 (by simp) fin7Split43 .orbit3b (by simp) (hAZ43 .orbit3b (by simp))
        ℓ m hℓm hspan with hQ0 | ⟨b, hb_ne, hhom1, _⟩
    · have hu_all : ∀ j : Fin 4, orbitFun F .orbit1 j ∈
          Submodule.span F (Set.range fun k : Fin 5 =>
            MvPolynomial.rename (perm3b4.symm ∘ fin7Split43.symm ∘ Sum.inl)
              (splitGateA (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k))) *
            MvPolynomial.rename (perm3b4.symm ∘ fin7Split43.symm ∘ Sum.inr)
              (splitGateB (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))) := by
        intro j
        let j' : Fin 4 := match j with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0
        have hd := hdrop_span fin7Split43 hQ0 j'
        have heq : MvPolynomial.rename (perm3b4.symm ∘ fin7Split43.symm)
            (dropPureA (MvPolynomial.rename fin7Split43 (orbitFun F .orbit3b j'))) =
            orbitFun F .orbit1 j := by
          dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply]
          fin_cases j <;> simp [j', orbitFun, perm3b4, fin7Split43, setBZero] <;> ring
        have hmap := Submodule.mem_map_of_mem (f := (MvPolynomial.rename (R := F) (perm3b4.symm ∘ fin7Split43.symm)).toLinearMap) hd
        rw [AlgHom.toLinearMap_apply, heq, Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨k, ?_⟩
        rw [AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
        rfl
      exact false_of_orbit1_rank5 _ _ (fun k => ⟨((splitGateA_isHomogeneous _ _).rename_isHomogeneous).totalDegree_le,
        ((splitGateB_isHomogeneous _ _).rename_isHomogeneous).totalDegree_le⟩) hu_all
    · have h0 := hhom1 (by decide) 0
      have h1 := hhom1 (by decide) 1
      have hc0 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 1 1)) h0
      have hc1 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 0 1)) h1
      have hc2 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 1 1)) h1
      simp only [coeff_homogeneousComponent_one_single, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0 hc1 hc2
      have hb1 : b 1 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc0
      have hb0 : b 0 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc1
      have hb2 : b 2 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc2
      apply hb_ne; ext x; fin_cases x <;> assumption
  · rcases c2_five_pureB_dichotomy h2 (by simp) fin7Split43 .orbit4 (by simp) (hAZ43 .orbit4 (by simp))
        ℓ m hℓm hspan with hQ0 | ⟨b, hb_ne, hhom1, _⟩
    · have hu_all : ∀ j : Fin 4, orbitFun F .orbit1 j ∈
          Submodule.span F (Set.range fun k : Fin 5 =>
            MvPolynomial.rename (perm3b4.symm ∘ fin7Split43.symm ∘ Sum.inl)
              (splitGateA (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k))) *
            MvPolynomial.rename (perm3b4.symm ∘ fin7Split43.symm ∘ Sum.inr)
              (splitGateB (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))) := by
        intro j
        let j' : Fin 4 := match j with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0
        have hd := hdrop_span fin7Split43 hQ0 j'
        have heq : MvPolynomial.rename (perm3b4.symm ∘ fin7Split43.symm)
            (dropPureA (MvPolynomial.rename fin7Split43 (orbitFun F .orbit4 j'))) =
            orbitFun F .orbit1 j := by
          dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply]
          fin_cases j <;> simp [j', orbitFun, perm3b4, fin7Split43, setBZero] <;> ring
        have hmap := Submodule.mem_map_of_mem (f := (MvPolynomial.rename (R := F) (perm3b4.symm ∘ fin7Split43.symm)).toLinearMap) hd
        rw [AlgHom.toLinearMap_apply, heq, Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨k, ?_⟩
        rw [AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
        rfl
      exact false_of_orbit1_rank5 _ _ (fun k => ⟨((splitGateA_isHomogeneous _ _).rename_isHomogeneous).totalDegree_le,
        ((splitGateB_isHomogeneous _ _).rename_isHomogeneous).totalDegree_le⟩) hu_all
    · have h0 := hhom1 (by decide) 0
      have h1 := hhom1 (by decide) 1
      have hc0 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 1 1)) h0
      have hc1 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 0 1)) h1
      have hc2 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 1 1)) h1
      simp only [coeff_homogeneousComponent_one_single, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0 hc1 hc2
      have hb1 : b 1 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc0
      have hb0 : b 0 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc1
      have hb2 : b 2 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc2
      apply hb_ne; ext x; fin_cases x <;> assumption
  · rcases c2_five_pureB_dichotomy h2 (by simp) fin7Split43 .orbit5 (by simp) (hAZ43 .orbit5 (by simp))
        ℓ m hℓm hspan with hQ0 | ⟨b, hb_ne, hhom1, _⟩
    · have hu_all : ∀ j : Fin 4, orbitFun F .orbit2 j ∈
          Submodule.span F (Set.range fun k : Fin 5 =>
            MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inr)
              (splitGateB (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k))) *
            MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm ∘ Sum.inl)
              (splitGateA (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))) := by
        intro j
        let j' : Fin 4 := match j with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
        have hd := hdrop_span fin7Split43 hQ0 j'
        have heq : MvPolynomial.rename (perm3a5.symm ∘ fin7Split43.symm)
            (dropPureA (MvPolynomial.rename fin7Split43 (orbitFun F .orbit5 j'))) =
            orbitFun F .orbit2 j := by
          dsimp only [dropPureA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply]
          fin_cases j <;> simp [j', orbitFun, perm3a5, fin7Split43, setBZero] <;> ring
        have hmap := Submodule.mem_map_of_mem (f := (MvPolynomial.rename (R := F) (perm3a5.symm ∘ fin7Split43.symm)).toLinearMap) hd
        rw [AlgHom.toLinearMap_apply, heq, Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨k, ?_⟩
        rw [AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename, mul_comm]
        rfl
      have h6 := orbit2_bilinear_rank_ge_six F 5 _ _
        (fun k => ⟨(splitGateB_isHomogeneous _ _).rename_isHomogeneous,
          (isHomogeneous_part_var_bound_5
            (splitGateA (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))
            (splitGateB (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))).1⟩)
        (fun k => ⟨(splitGateA_isHomogeneous _ _).rename_isHomogeneous,
          (isHomogeneous_part_var_bound_5
            (splitGateA (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))
            (splitGateB (MvPolynomial.rename fin7Split43 (ℓ k)) (MvPolynomial.rename fin7Split43 (m k)))).2⟩)
        hu_all
      omega
    · have h0 := hhom1 (by decide) 0
      have h1 := hhom1 (by decide) 1
      have hc0 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 0 1)) h0
      have hc2 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 1 1)) h0
      have hc1 := congrArg (fun p : MvPolynomial (Fin 4) F => p.coeff (Finsupp.single 0 1)) h1
      simp only [coeff_homogeneousComponent_one_single, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0 hc2 hc1
      have hb0 : b 0 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc0
      have hb2 : b 2 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc2
      have hb1 : b 1 = 0 := by
        simpa [orbitFun, fin7Split43, mul_sub, sub_mul, coeff_X_mul_C_single,
          coeff_C_mul_X_single, coeff_X_mul_X_single] using hc1
      apply hb_ne; ext x; fin_cases x <;> assumption

end Depth2OrbitLowerBound

end UnboundedFanInM2
