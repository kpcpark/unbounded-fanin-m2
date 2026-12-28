import UnboundedFanInM2.PartialHomogE13
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Module 7: `Orbit 3a` Singular-Line Partial Homogenization, Strassen Upper Bound, & Main Theorem `C_∞(M_2) = 7`

Resolving the open `C_∞(M_2) ∈ {6, 7}` problem of `arXiv:2611.23622v1` (*Partial Homogenization and the Structure of
Optimal Algebraic Algorithms*, Section 3 / Theorem 1.6 / Corollary E.17):
1. `orbit3a_unbounded_fanin_lb`: arbitrary-depth `6 ≤ C.productCount` on Orbit 3a (`a_11 + b_22 = 0`) over every
   field `F`, closing `xy ∤ Π` and `xy ∣ Π` (`D = 2, 3, 4` and `D ≥ 5` with `w(x)=w(y)=1, w(z')=2`).
2. `m2_strassen_upper_bound`: explicit 7-product `ArithCircuit` over EVERY `[Field F]` (including `char(F) = 2`).
3. `m2_unbounded_fanin_lb`, `m2_unbounded_fanin_exact` (every field), `..._char_two`, `..._F2`,
   `m2_unbounded_fanin_lb_char_ne_two`, `m2_unbounded_fanin_exact_char_ne_two` (`(2 : F) ≠ 0`), and
   `m2_unbounded_fanin_exact_char_zero` (`[CharZero F]`): `C_∞(M_2) = 7`.
-/

open scoped BigOperators

namespace UnboundedFanInM2

open Matrix Submodule Module

/-! ## Section 1: Orbit 3a Linear Coordinate Change (`x = a11, y = b12 - a12`), `evalXY0`, & Witnesses -/

section Orbit3aCoordinates

private lemma isHomogeneous_algHom_of_X {F σ τ : Type*} [CommRing F]
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (hX : ∀ i : σ, (φ (MvPolynomial.X i)).IsHomogeneous 1)
    {d : ℕ} {p : MvPolynomial σ F} (hp : p.IsHomogeneous d) :
    (φ p).IsHomogeneous d := by
  classical
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun m hm => ?_
  have hm_deg : m.sum (fun _ e => e) = d := by
    simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  refine (MvPolynomial.IsHomogeneous.C_mul ?_ _)
  have hprod : (∏ i ∈ m.support, φ (MvPolynomial.X i ^ m i)).IsHomogeneous (∑ i ∈ m.support, m i) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ (fun i => m i) fun i _ => ?_
    rw [map_pow]
    simpa [nsmul_eq_mul] using (hX i).pow (m i)
  rw [Finsupp.sum] at hm_deg
  exact hm_deg ▸ hprod

private lemma totalDegree_algHom_le_of_X {F σ τ : Type*} [CommRing F]
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (hX : ∀ i : σ, (φ (MvPolynomial.X i)).IsHomogeneous 1)
    (p : MvPolynomial σ F) :
    (φ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun d hd => ?_)
  have hd_le : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hhom : (φ (MvPolynomial.homogeneousComponent d p)).IsHomogeneous d :=
    isHomogeneous_algHom_of_X φ hX (MvPolynomial.homogeneousComponent_isHomogeneous d p)
  exact le_trans hhom.totalDegree_le hd_le

private lemma homogeneousComponent_algHom_of_X {F σ τ : Type*} [CommRing F]
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (hX : ∀ i : σ, (φ (MvPolynomial.X i)).IsHomogeneous 1)
    (d : ℕ) (p : MvPolynomial σ F) :
    MvPolynomial.homogeneousComponent d (φ p) = φ (MvPolynomial.homogeneousComponent d p) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  rw [map_sum]
  by_cases hd : d ≤ p.totalDegree
  · rw [Finset.sum_eq_single d]
    · exact MvPolynomial.homogeneousComponent_eq_self
        (isHomogeneous_algHom_of_X φ hX (MvPolynomial.homogeneousComponent_isHomogeneous d p))
    · intro i _ hid
      have hhom := isHomogeneous_algHom_of_X φ hX (MvPolynomial.homogeneousComponent_isHomogeneous i p)
      exact (MvPolynomial.homogeneousComponent_of_mem hhom).trans (ite_eq_right hid.symm)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
  · have hlt : p.totalDegree < d := lt_of_not_ge hd
    rw [MvPolynomial.homogeneousComponent_eq_zero d p hlt, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hi_le : i ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hhom := isHomogeneous_algHom_of_X φ hX (MvPolynomial.homogeneousComponent_isHomogeneous i p)
    exact (MvPolynomial.homogeneousComponent_of_mem hhom).trans (ite_eq_right (by omega))

/-- Invertible linear coordinate change on Orbit 3a (`Fin 7`):
    `0 ↦ x = a11`, `1 ↦ a12`, `2 ↦ a21`, `3 ↦ a22`, `4 ↦ b11`, `5 ↦ y + a12 = b12`, `6 ↦ b21`. -/
noncomputable def orbit3aCoordHom (F : Type*) [CommRing F] :
    MvPolynomial (Fin 7) F →ₐ[F] MvPolynomial (Fin 7) F :=
  MvPolynomial.aeval fun i => match i.val with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 2
    | 2 => MvPolynomial.X 3
    | 3 => MvPolynomial.X 4
    | 4 => MvPolynomial.X 5
    | 5 => MvPolynomial.X 1 + MvPolynomial.X 2
    | _ => MvPolynomial.X 6

noncomputable def orbit3aCoordInvHom (F : Type*) [CommRing F] :
    MvPolynomial (Fin 7) F →ₐ[F] MvPolynomial (Fin 7) F :=
  MvPolynomial.aeval fun i => match i.val with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 5 - MvPolynomial.X 1
    | 2 => MvPolynomial.X 1
    | 3 => MvPolynomial.X 2
    | 4 => MvPolynomial.X 3
    | 5 => MvPolynomial.X 4
    | _ => MvPolynomial.X 6

noncomputable def orbit3aCoordEquiv (F : Type*) [CommRing F] :
    MvPolynomial (Fin 7) F ≃ₐ[F] MvPolynomial (Fin 7) F where
  toFun := orbit3aCoordHom F
  invFun := orbit3aCoordInvHom F
  left_inv p := by
    change ((orbit3aCoordInvHom F).comp (orbit3aCoordHom F)) p = p
    have hid : (orbit3aCoordInvHom F).comp (orbit3aCoordHom F) = AlgHom.id F _ := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [orbit3aCoordHom, orbit3aCoordInvHom]
    rw [hid, AlgHom.id_apply]
  right_inv p := by
    change ((orbit3aCoordHom F).comp (orbit3aCoordInvHom F)) p = p
    have hid : (orbit3aCoordHom F).comp (orbit3aCoordInvHom F) = AlgHom.id F _ := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [orbit3aCoordHom, orbit3aCoordInvHom]
    rw [hid, AlgHom.id_apply]
  map_mul' := (orbit3aCoordHom F).map_mul
  map_add' := (orbit3aCoordHom F).map_add
  commutes' := (orbit3aCoordHom F).commutes

private lemma orbit3aCoordEquiv_hom_X {F : Type*} [CommRing F] (i : Fin 7) :
    ((orbit3aCoordEquiv F).toAlgHom (MvPolynomial.X i)).IsHomogeneous 1 := by
  fin_cases i <;> simp [orbit3aCoordEquiv, orbit3aCoordHom]
  · exact MvPolynomial.isHomogeneous_X F 0
  · exact MvPolynomial.isHomogeneous_X F 2
  · exact MvPolynomial.isHomogeneous_X F 3
  · exact MvPolynomial.isHomogeneous_X F 4
  · exact MvPolynomial.isHomogeneous_X F 5
  · exact (MvPolynomial.isHomogeneous_X F 1).add (MvPolynomial.isHomogeneous_X F 2)
  · exact MvPolynomial.isHomogeneous_X F 6

private lemma orbit3aCoordEquiv_symm_hom_X {F : Type*} [CommRing F] (i : Fin 7) :
    ((orbit3aCoordEquiv F).symm.toAlgHom (MvPolynomial.X i)).IsHomogeneous 1 := by
  fin_cases i <;> simp [orbit3aCoordEquiv, orbit3aCoordInvHom]
  · exact MvPolynomial.isHomogeneous_X F 0
  · exact (MvPolynomial.isHomogeneous_X F 5).sub (MvPolynomial.isHomogeneous_X F 1)
  · exact MvPolynomial.isHomogeneous_X F 1
  · exact MvPolynomial.isHomogeneous_X F 2
  · exact MvPolynomial.isHomogeneous_X F 3
  · exact MvPolynomial.isHomogeneous_X F 4
  · exact MvPolynomial.isHomogeneous_X F 6

private lemma orbit3aCoordEquiv_isHomogeneous {F : Type*} [CommRing F] {d : ℕ}
    {p : MvPolynomial (Fin 7) F} (hp : p.IsHomogeneous d) :
    (orbit3aCoordEquiv F p).IsHomogeneous d :=
  isHomogeneous_algHom_of_X (orbit3aCoordEquiv F).toAlgHom orbit3aCoordEquiv_hom_X hp

private lemma orbit3aCoordEquiv_symm_isHomogeneous {F : Type*} [CommRing F] {d : ℕ}
    {p : MvPolynomial (Fin 7) F} (hp : p.IsHomogeneous d) :
    ((orbit3aCoordEquiv F).symm p).IsHomogeneous d :=
  isHomogeneous_algHom_of_X (orbit3aCoordEquiv F).symm.toAlgHom orbit3aCoordEquiv_symm_hom_X hp

private lemma orbit3aCoordEquiv_totalDegree {F : Type*} [CommRing F]
    (p : MvPolynomial (Fin 7) F) :
    (orbit3aCoordEquiv F p).totalDegree = p.totalDegree := by
  apply le_antisymm
  · exact totalDegree_algHom_le_of_X (orbit3aCoordEquiv F).toAlgHom orbit3aCoordEquiv_hom_X p
  · have h := totalDegree_algHom_le_of_X
      (orbit3aCoordEquiv F).symm.toAlgHom orbit3aCoordEquiv_symm_hom_X (orbit3aCoordEquiv F p)
    simpa using h

/-- Orbit 3a target polynomials in the singular-line coordinate system `(x, y, a12, a21, a22, b11, b21)`. -/
noncomputable def orbit3aCoordFun (F : Type*) [CommRing F] (k : Fin 4) :
    MvPolynomial (Fin 7) F :=
  let x : Fin 7 → MvPolynomial (Fin 7) F := MvPolynomial.X
  match k with
  | 0 => x 0 * x 5 + x 2 * x 6
  | 1 => x 0 * x 1
  | 2 => x 3 * x 5 + x 4 * x 6
  | 3 => x 3 * (x 1 + x 2) - x 4 * x 0

private lemma orbit3aCoordFun_eq (F : Type*) [CommRing F] (k : Fin 4) :
    orbit3aCoordEquiv F (orbitFun F .orbit3a k) = orbit3aCoordFun F k := by
  fin_cases k
  · simp [orbit3aCoordEquiv, orbit3aCoordHom, orbitFun, orbit3aCoordFun]
  · simp [orbit3aCoordEquiv, orbit3aCoordHom, orbitFun, orbit3aCoordFun]; ring
  · simp [orbit3aCoordEquiv, orbit3aCoordHom, orbitFun, orbit3aCoordFun]
  · simp [orbit3aCoordEquiv, orbit3aCoordHom, orbitFun, orbit3aCoordFun]

private lemma orbit3aCoordFun_isHomogeneous_two (F : Type*) [CommRing F] (k : Fin 4) :
    (orbit3aCoordFun F k).IsHomogeneous 2 := by
  rw [← orbit3aCoordFun_eq]
  apply orbit3aCoordEquiv_isHomogeneous
  have hm : ∀ a b : Fin 7,
      ((MvPolynomial.X a : MvPolynomial (Fin 7) F) * MvPolynomial.X b).IsHomogeneous 2 :=
    fun a b => (MvPolynomial.isHomogeneous_X F a).mul (MvPolynomial.isHomogeneous_X F b)
  fin_cases k <;> simp only [orbitFun]
  · exact (hm 0 4).add (hm 1 6)
  · exact (hm 0 5).sub (hm 1 0)
  · exact (hm 2 4).add (hm 3 6)
  · exact (hm 2 5).sub (hm 3 0)

private lemma orbit3aCoord_linearIndependent {F : Type*} [Field F] :
    LinearIndependent F (orbit3aCoordFun F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : (orbit3aCoordEquiv F) (∑ k : Fin 4, c k • orbitFun F .orbit3a k) = 0 := by
    rw [map_sum]
    simp_rw [map_smul, orbit3aCoordFun_eq]
    exact hc
  have h0 : ∑ k : Fin 4, c k • orbitFun F .orbit3a k = 0 :=
    (orbit3aCoordEquiv F).injective (hc'.trans (map_zero _).symm)
  exact Fintype.linearIndependent_iff.mp
    (orbit_linearIndependent F .orbit3a (by simp)) c h0

private lemma orbit3aCoord_unique_rank2_line {F : Type*} [Field F]
    (g : Fin 4 → F) (ℓ₁ ℓ₂ : MvPolynomial (Fin 7) F)
    (h₁ : ℓ₁.IsHomogeneous 1) (h₂ : ℓ₂.IsHomogeneous 1)
    (heq : (∑ k : Fin 4, g k • orbit3aCoordFun F k) = ℓ₁ * ℓ₂) :
    g 0 = 0 ∧ g 2 = 0 ∧ g 3 = 0 := by
  have heq' : (∑ k : Fin 4, g k • orbitFun F .orbit3a k) =
      (orbit3aCoordEquiv F).symm ℓ₁ * (orbit3aCoordEquiv F).symm ℓ₂ := by
    apply (orbit3aCoordEquiv F).injective
    rw [map_sum, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    simp_rw [map_smul, orbit3aCoordFun_eq]
    exact heq
  exact orbit3a_unique_rank2_line F g _ _
    (orbit3aCoordEquiv_symm_isHomogeneous h₁) (orbit3aCoordEquiv_symm_isHomogeneous h₂) heq'

private lemma orbit3aCoord_c2_ge_six {F : Type*} [Field F]
    (ℓ m : Fin 5 → MvPolynomial (Fin 7) F)
    (hℓm : ∀ k, (ℓ k).IsHomogeneous 1 ∧ (m k).IsHomogeneous 1)
    (hspan : ∀ j : Fin 4, orbit3aCoordFun F j ∈ Submodule.span F (Set.range fun k => ℓ k * m k)) :
    False := by
  let ψ := (orbit3aCoordEquiv F).symm
  refine orbit_c2_ge_six F .orbit3a (by simp)
    ⟨fun k => ψ (ℓ k), fun k => ψ (m k), fun k =>
      ⟨orbit3aCoordEquiv_symm_isHomogeneous (hℓm k).1,
       orbit3aCoordEquiv_symm_isHomogeneous (hℓm k).2⟩,
      fun p hp => ?_⟩
  rw [orbitPolys_eq_orbitFun] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have hmem : ∀ j : Fin 4, orbitFun F .orbit3a j ∈
      Submodule.span F (Set.range fun k => ψ (ℓ k) * ψ (m k)) := by
    intro j
    have hj := Submodule.mem_map_of_mem (f := ψ.toLinearMap) (hspan j)
    rw [Submodule.map_span] at hj
    have hj_eq : ψ.toLinearMap (orbit3aCoordFun F j) = orbitFun F .orbit3a j := by
      change ψ (orbit3aCoordFun F j) = orbitFun F .orbit3a j
      dsimp only [ψ]
      rw [← orbit3aCoordFun_eq, AlgEquiv.symm_apply_apply]
    rw [hj_eq] at hj
    refine Submodule.span_le.mpr ?_ hj
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨k, by simp [ψ]⟩
  rcases hp with rfl | rfl | rfl | rfl <;> exact hmem _

/-- Evaluate `x = y = 0` (`X 0 = 0, X 1 = 0`) into `Fin 5` (`a12, a21, a22, b11, b21`). -/
noncomputable def evalXY0 (F : Type*) [CommRing F] :
    MvPolynomial (Fin 7) F →ₐ[F] MvPolynomial (Fin 5) F :=
  MvPolynomial.aeval fun i => match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => MvPolynomial.X 0
    | 3 => MvPolynomial.X 1
    | 4 => MvPolynomial.X 2
    | 5 => MvPolynomial.X 3
    | _ => MvPolynomial.X 4

private lemma evalXY0_X_0 {F : Type*} [CommRing F] : evalXY0 F (MvPolynomial.X 0) = 0 := by
  simp [evalXY0]

private lemma evalXY0_X_1 {F : Type*} [CommRing F] : evalXY0 F (MvPolynomial.X 1) = 0 := by
  simp [evalXY0]

private lemma evalXY0_T2 {F : Type*} [CommRing F] :
    evalXY0 F (orbit3aCoordFun F 2) =
      MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4 := by
  simp [evalXY0, orbit3aCoordFun]

private lemma evalXY0_hom_X {F : Type*} [CommRing F] (i : Fin 7) :
    (evalXY0 F (MvPolynomial.X i)).IsHomogeneous 1 := by
  fin_cases i <;> simp [evalXY0]
  · exact MvPolynomial.isHomogeneous_zero _ _ 1
  · exact MvPolynomial.isHomogeneous_zero _ _ 1
  · exact MvPolynomial.isHomogeneous_X F 0
  · exact MvPolynomial.isHomogeneous_X F 1
  · exact MvPolynomial.isHomogeneous_X F 2
  · exact MvPolynomial.isHomogeneous_X F 3
  · exact MvPolynomial.isHomogeneous_X F 4

private lemma evalXY0_isHomogeneous {F : Type*} [CommRing F] {d : ℕ}
    {p : MvPolynomial (Fin 7) F} (hp : p.IsHomogeneous d) :
    (evalXY0 F p).IsHomogeneous d :=
  isHomogeneous_algHom_of_X (evalXY0 F) evalXY0_hom_X hp

private lemma evalXY0_totalDegree_le {F : Type*} [CommRing F]
    (p : MvPolynomial (Fin 7) F) :
    (evalXY0 F p).totalDegree ≤ p.totalDegree :=
  totalDegree_algHom_le_of_X (evalXY0 F) evalXY0_hom_X p

private lemma evalXY0_homogeneousComponent {F : Type*} [CommRing F]
    (d : ℕ) (p : MvPolynomial (Fin 7) F) :
    evalXY0 F (MvPolynomial.homogeneousComponent d p) =
      MvPolynomial.homogeneousComponent d (evalXY0 F p) :=
  (homogeneousComponent_algHom_of_X (evalXY0 F) evalXY0_hom_X d p).symm

private lemma det_swap2_swap2' {F : Type*} [CommRing F] :
    (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) F).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ_zero_eq_one, Matrix.det_fin_three, Fin.succAbove]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]

private lemma orbit3a_T2_sub_xy_hessian_det {F : Type*} [CommRing F] (α : F) :
    ((hessian2 (orbit3aCoordFun F 2 - α • (MvPolynomial.X 0 * MvPolynomial.X 1))).submatrix
      ![3, 5, 4, 6] ![3, 5, 4, 6]).det = 1 := by
  have hM : (hessian2 (orbit3aCoordFun F 2 - α • (MvPolynomial.X 0 * MvPolynomial.X 1))).submatrix
      ![3, 5, 4, 6] ![3, 5, 4, 6] =
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [orbit3aCoordFun, hessian2_X_mul_X, Fin.reduceEq]
  rw [hM, det_swap2_swap2']

private lemma orbit3a_evalXY0_T2_hessian_det {F : Type*} [CommRing F] :
    ((hessian2 (evalXY0 F (orbit3aCoordFun F 2))).submatrix ![1, 3, 2, 4] ![1, 3, 2, 4]).det = 1 := by
  have hM : (hessian2 (evalXY0 F (orbit3aCoordFun F 2))).submatrix ![1, 3, 2, 4] ![1, 3, 2, 4] =
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [evalXY0_T2, hessian2_X_mul_X, Fin.reduceEq]
  rw [hM, det_swap2_swap2']

private lemma orbit3a_T2_not_in_xy_plus_span3 {F : Type*} [Field F]
    (b : Fin 3 → MvPolynomial (Fin 7) F) (hb : ∀ a : Fin 3, (b a).IsHomogeneous 1)
    (α : F)
    (hq : orbit3aCoordFun F 2 - α • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F (affineSet F (Fin 7) ∪
        { p | ∃ m₁ ∈ Submodule.span F (Set.range b),
              ∃ m₂ ∈ Submodule.span F (Set.range b), p = m₁ * m₂ })) :
    False := by
  have h0 := submatrix_det_eq_zero_of_rank_lt _
    (lt_of_le_of_lt (hessian2_rank_le_of_in_span_linear b hb hq) (by decide))
    ![3, 5, 4, 6] ![3, 5, 4, 6]
  rw [orbit3a_T2_sub_xy_hessian_det] at h0
  exact one_ne_zero h0

private lemma orbit3a_evalXY0_T2_not_in_span3 {F : Type*} [Field F]
    (b : Fin 3 → MvPolynomial (Fin 5) F) (hb : ∀ a : Fin 3, (b a).IsHomogeneous 1)
    (hq : evalXY0 F (orbit3aCoordFun F 2) ∈
      Submodule.span F (affineSet F (Fin 5) ∪
        { p | ∃ m₁ ∈ Submodule.span F (Set.range b),
              ∃ m₂ ∈ Submodule.span F (Set.range b), p = m₁ * m₂ })) :
    False := by
  have h0 := submatrix_det_eq_zero_of_rank_lt _
    (lt_of_le_of_lt (hessian2_rank_le_of_in_span_linear b hb hq) (by decide))
    ![1, 3, 2, 4] ![1, 3, 2, 4]
  rw [orbit3a_evalXY0_T2_hessian_det] at h0
  exact one_ne_zero h0

private lemma orbit3a_evalXY0_T2_ne_zero {F : Type*} [CommRing F] [Nontrivial F] :
    evalXY0 F (orbit3aCoordFun F 2) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 5) F =>
    p.coeff (Finsupp.single 1 1 + Finsupp.single 3 1)) h0
  rw [evalXY0_T2] at hc
  have h1 : (MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 5) F).coeff
      (Finsupp.single 1 1 + Finsupp.single 3 1) = 1 := by
    rw [← pow_one (MvPolynomial.X 1 : MvPolynomial (Fin 5) F),
      ← pow_one (MvPolynomial.X 3 : MvPolynomial (Fin 5) F),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have h2 : (MvPolynomial.X 2 * MvPolynomial.X 4 : MvPolynomial (Fin 5) F).coeff
      (Finsupp.single 1 1 + Finsupp.single 3 1) = 0 := by
    rw [← pow_one (MvPolynomial.X 2 : MvPolynomial (Fin 5) F),
      ← pow_one (MvPolynomial.X 4 : MvPolynomial (Fin 5) F),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have hf := DFunLike.congr_fun heq 1
    simp at hf
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

private lemma orbit3a_evalXY0_T2_totalDegree_two {F : Type*} [Field F] :
    (evalXY0 F (orbit3aCoordFun F 2)).totalDegree = 2 := by
  have hhom : (evalXY0 F (orbit3aCoordFun F 2)).IsHomogeneous 2 :=
    evalXY0_isHomogeneous (orbit3aCoordFun_isHomogeneous_two F 2)
  exact hhom.totalDegree orbit3a_evalXY0_T2_ne_zero

end Orbit3aCoordinates

/-! ## Section 2: UFD / Affine-Product Uniqueness & `revPoly` Polynomial-Reversal Helpers -/

section PolyHelpers

private lemma totalDegree_list_prod_eq {F V : Type*} [Field F]
    (L : List (MvPolynomial V F)) (hL : ∀ u ∈ L, u ≠ 0) :
    L.prod.totalDegree = (L.map MvPolynomial.totalDegree).sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    have hu : u ≠ 0 := hL u (by simp)
    have hL' : ∀ w ∈ L, w ≠ 0 := fun w hw => hL w (by simp [hw])
    have hprod : L.prod ≠ 0 := List.prod_ne_zero (fun h0 => hL' 0 h0 rfl)
    rw [List.prod_cons, List.map_cons, List.sum_cons, totalDegree_mul_eq hu hprod, ih hL']

private lemma homogeneousComponent_top_list_prod {F V : Type*} [Field F]
    (L : List (MvPolynomial V F)) (hL : ∀ u ∈ L, u ≠ 0) :
    MvPolynomial.homogeneousComponent (L.map MvPolynomial.totalDegree).sum L.prod =
      (L.map fun u => MvPolynomial.homogeneousComponent u.totalDegree u).prod := by
  induction L with
  | nil => simp
  | cons u L ih =>
    have hL' : ∀ w ∈ L, w ≠ 0 := fun w hw => hL w (by simp [hw])
    rw [List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons,
      ← totalDegree_list_prod_eq L hL', homogeneousComponent_top_mul,
      totalDegree_list_prod_eq L hL', ih hL']

private lemma isUnit_mvPolynomial_eq_C {F V : Type*} [Field F]
    {u : MvPolynomial V F} (hu : IsUnit u) :
    ∃ c : F, c ≠ 0 ∧ u = MvPolynomial.C c := by
  obtain ⟨v, huv⟩ := hu
  have h0v : (v : MvPolynomial V F).totalDegree = 0 := by
    have hmul : ((v : MvPolynomial V F) * ↑v⁻¹).totalDegree = 0 := by simp
    rw [totalDegree_mul_eq v.ne_zero (v⁻¹ : (MvPolynomial V F)ˣ).ne_zero] at hmul
    omega
  have h0u : u.totalDegree = 0 := huv ▸ h0v
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0u
  refine ⟨u.coeff 0, ?_, hc⟩
  rintro h0
  rw [h0, map_zero] at hc
  exact v.ne_zero (by rw [huv, hc])

private lemma associated_of_isHomogeneous_one_iff {F V : Type*} [Field F]
    {x y : MvPolynomial V F} :
    Associated x y ↔ ∃ c : F, c ≠ 0 ∧ y = c • x := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, hc0, huc⟩ := isUnit_mvPolynomial_eq_C u.isUnit
    refine ⟨c, hc0, ?_⟩
    rw [mul_comm, huc, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  · rintro ⟨c, hc0, rfl⟩
    refine ⟨⟨MvPolynomial.C c, MvPolynomial.C c⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hc0, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]⟩, ?_⟩
    rw [mul_comm, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma prime_dvd_list_prod {R : Type*} [CommRing R]
    {p : R} (hp : Prime p) {L : List R} (hdvd : p ∣ L.prod) :
    ∃ b ∈ L, p ∣ b := by
  induction L with
  | nil =>
    rw [List.prod_nil] at hdvd
    exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | cons b L ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_or_dvd hdvd with hb | hL
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨y, hyL, hpy⟩ := ih hL
      exact ⟨y, by simp [hyL], hpy⟩

private lemma associated_list_prod_prime_perm {F V : Type*} [Field F]
    {A B : List (MvPolynomial V F)}
    (hA : ∀ a ∈ A, Prime a) (hB : ∀ b ∈ B, Prime b)
    (hass : Associated A.prod B.prod) :
    ∃ B' : List (MvPolynomial V F), B.Perm B' ∧ List.Forall₂ Associated A B' := by
  classical
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact ⟨[], List.Perm.refl [], List.Forall₂.nil⟩
    | cons b B =>
      exfalso
      have hb_unit : IsUnit b := isUnit_of_mul_isUnit_left (hass.isUnit_iff.mp (by simp))
      exact (hB b (by simp)).not_isUnit hb_unit
  | cons a A ih =>
    have ha_prime : Prime a := hA a (by simp)
    obtain ⟨b, hb_mem, hab_dvd⟩ := prime_dvd_list_prod ha_prime (dvd_trans ⟨A.prod, rfl⟩ hass.dvd)
    have hb_prime : Prime b := hB b hb_mem
    obtain ⟨c, hbc⟩ := hab_dvd
    rcases hb_prime.irreducible.isUnit_or_isUnit hbc with ha_u | hc_u
    · exact absurd ha_u ha_prime.not_isUnit
    · obtain ⟨uc, huc⟩ := hc_u
      have hab_ass : Associated a b := ⟨uc, by rw [hbc, huc]⟩
      have hperm_b : B.Perm (b :: B.erase b) := List.perm_cons_erase hb_mem
      have hB_prod : B.prod = b * (B.erase b).prod := by simpa using hperm_b.prod_eq
      have hass_rest : Associated A.prod (B.erase b).prod := by
        obtain ⟨u, hu⟩ := hass
        have heq : a * (A.prod * (u : MvPolynomial V F)) = a * ((uc : MvPolynomial V F) * (B.erase b).prod) := by
          calc a * (A.prod * ↑u) = (a * A.prod) * ↑u := by ring
            _ = B.prod * 1 := by rw [← List.prod_cons, hu, mul_one]
            _ = a * (↑uc * (B.erase b).prod) := by rw [mul_one, hB_prod, hbc, huc, mul_assoc]
        have hcancel := mul_left_cancel₀ ha_prime.ne_zero heq
        refine ⟨u * uc⁻¹, ?_⟩
        calc A.prod * ↑(u * uc⁻¹) = (A.prod * ↑u) * ↑uc⁻¹ := by simp [mul_assoc]
          _ = (↑uc * (B.erase b).prod) * ↑uc⁻¹ := by rw [hcancel]
          _ = (B.erase b).prod * (↑uc * ↑uc⁻¹) := by ring
          _ = (B.erase b).prod := by simp
      obtain ⟨B', hperm_rest, hforall⟩ :=
        ih (fun x hx => hA x (by simp [hx])) (fun x hx => hB x (List.mem_of_mem_erase hx)) hass_rest
      exact ⟨b :: B', hperm_b.trans (List.Perm.cons b hperm_rest), List.Forall₂.cons hab_ass hforall⟩

private lemma dedupAssoc_exists {F V : Type*} [Field F]
    (M : List (MvPolynomial V F)) (hM : ∀ x ∈ M, x.IsHomogeneous 1 ∧ x ≠ 0) :
    ∃ reps : List (MvPolynomial V F),
      (∀ g ∈ reps, g.IsHomogeneous 1 ∧ g ≠ 0) ∧
      reps.Pairwise (fun x y => ¬ Associated x y) ∧
      (∀ x ∈ M, ∃ g ∈ reps, Associated x g) := by
  classical
  induction M with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x M ih =>
    have hx := hM x (by simp)
    obtain ⟨reps, hreps_mem, hreps_pw, hreps_cov⟩ := ih (fun y hy => hM y (by simp [hy]))
    by_cases hcov : ∃ g ∈ reps, Associated x g
    · refine ⟨reps, hreps_mem, hreps_pw, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with hxy | hyM
      · exact hxy ▸ hcov
      · exact hreps_cov y hyM
    · refine ⟨x :: reps, fun g hg => ?_, ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hgr
        · exact hx
        · exact hreps_mem g hgr
      · exact List.pairwise_cons.mpr ⟨fun g hgr hxa => hcov ⟨g, hgr, hxa⟩, hreps_pw⟩
      · rcases List.mem_cons.mp hy with hxy | hyM
        · exact ⟨x, by simp, hxy ▸ Associated.refl x⟩
        · obtain ⟨g, hgr, hyg⟩ := hreps_cov y hyM
          exact ⟨g, by simp [hgr], hyg⟩

private lemma dvd_prime_list_of_totalDegree_two {F V : Type*} [Field F]
    {q : MvPolynomial V F} (hq_hom : q.IsHomogeneous 2) (hq_deg : q.totalDegree = 2)
    {M : List (MvPolynomial V F)} (hM : ∀ ℓ ∈ M, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0)
    (hdvd : q ∣ M.prod) :
    ∃ (c : F) (ℓ₁ ℓ₂ : MvPolynomial V F),
      ℓ₁.IsHomogeneous 1 ∧ ℓ₂.IsHomogeneous 1 ∧ q = (c • ℓ₁) * ℓ₂ := by
  have hq_ne : q ≠ 0 := fun h0 => by simp [h0] at hq_deg
  have hq_not_unit : ¬ IsUnit q := fun hu => by
    obtain ⟨c, _, hc⟩ := isUnit_mvPolynomial_eq_C hu
    have h0 : q.totalDegree = 0 := hc ▸ MvPolynomial.totalDegree_C c
    omega
  have hfac_ne : UniqueFactorizationMonoid.factors q ≠ 0 := by
    intro hf
    have hass := UniqueFactorizationMonoid.factors_prod hq_ne
    rw [hf, Multiset.prod_zero] at hass
    exact hq_not_unit ((Associated.symm hass).isUnit_iff.mpr isUnit_one)
  obtain ⟨f, hf_mem⟩ := Multiset.exists_mem_of_ne_zero hfac_ne
  have hf_prime : Prime f := UniqueFactorizationMonoid.prime_of_factor f hf_mem
  have hf_dvd_q : f ∣ q := UniqueFactorizationMonoid.dvd_of_mem_factors hf_mem
  have hM_prime : ∀ ℓ ∈ M, Prime ℓ := fun ℓ hℓ =>
    mvPolynomial_prime_of_totalDegree_one ((hM ℓ hℓ).1.totalDegree (hM ℓ hℓ).2)
  obtain ⟨ℓ, hℓM, hf_dvd_ℓ⟩ := prime_dvd_list_prod hf_prime (dvd_trans hf_dvd_q hdvd)
  obtain ⟨g, hqg⟩ := hf_dvd_q
  have hg_ne : g ≠ 0 := fun hg0 => hq_ne (by rw [hqg, hg0, mul_zero])
  have hf_deg1 : f.totalDegree = 1 := by
    obtain ⟨w, hℓw⟩ := hf_dvd_ℓ
    rcases (hM_prime ℓ hℓM).irreducible.isUnit_or_isUnit hℓw with hfu | hwu
    · exact absurd hfu hf_prime.not_isUnit
    · obtain ⟨c, hc0, hwc⟩ := isUnit_mvPolynomial_eq_C hwu
      have hℓ1 : ℓ.totalDegree = 1 := (hM ℓ hℓM).1.totalDegree (hM ℓ hℓM).2
      have hmul : ℓ.totalDegree = f.totalDegree + w.totalDegree := by
        rw [hℓw]; exact totalDegree_mul_eq hf_prime.ne_zero (by rw [hwc]; simp [hc0])
      have hw0 : w.totalDegree = 0 := hwc ▸ MvPolynomial.totalDegree_C c
      omega
  have hg_deg1 : g.totalDegree = 1 := by
    have hmul : q.totalDegree = f.totalDegree + g.totalDegree := by
      rw [hqg]; exact totalDegree_mul_eq hf_prime.ne_zero hg_ne
    omega
  have htop := homogeneousComponent_top_mul f g
  rw [hf_deg1, hg_deg1, ← hqg, MvPolynomial.homogeneousComponent_eq_self hq_hom] at htop
  refine ⟨1, MvPolynomial.homogeneousComponent 1 f, MvPolynomial.homogeneousComponent 1 g,
    MvPolynomial.homogeneousComponent_isHomogeneous 1 f,
    MvPolynomial.homogeneousComponent_isHomogeneous 1 g, ?_⟩
  rw [one_smul, htop]

private lemma mem_span_affineSet_of_totalDegree_le_one' {F V : Type*} [Field F] [Fintype V]
    {p : MvPolynomial V F} (hp : p.totalDegree ≤ 1) :
    p ∈ Submodule.span F (affineSet F V) := by
  classical
  rw [eq_C_add_sum_X_of_totalDegree_le_one hp]
  refine Submodule.add_mem _ (C_mem_span_affineSet _) (Submodule.sum_mem _ fun i _ => ?_)
  rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (X_mem_span_affineSet i)

private lemma totalDegree_le_two_of_homogeneousComponent_eq_zero {F V : Type*} [CommRing F]
    {p : MvPolynomial V F}
    (hp : ∀ d : ℕ, 3 ≤ d → MvPolynomial.homogeneousComponent d p = 0) :
    p.totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  by_contra hgt
  have hm2 : 2 < m.sum fun _ e => e := by
    simpa [Finsupp.card_toMultiset] using Nat.lt_of_not_le hgt
  have hle3 : 3 ≤ m.degree := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
    simpa [smul_eq_mul, mul_one] using Nat.succ_le_of_lt hm2
  have hc := congrArg (fun q : MvPolynomial V F => q.coeff m) (hp m.degree hle3)
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl,
    AddMonoidAlgebra.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

private lemma span_three_of_finrank_le_three {F V : Type*} [Field F]
    (S₀ : Submodule F (MvPolynomial V F)) [Module.Finite F S₀]
    (hS₀ : ∀ m ∈ S₀, m.IsHomogeneous 1) (hdim : Module.finrank F S₀ ≤ 3) :
    ∃ b : Fin 3 → MvPolynomial V F,
      (∀ a : Fin 3, (b a).IsHomogeneous 1) ∧ S₀ ≤ Submodule.span F (Set.range b) := by
  let B := Module.finBasis F S₀
  let b : Fin 3 → MvPolynomial V F := fun i =>
    if h : (i : ℕ) < Module.finrank F S₀ then (B ⟨i, h⟩ : MvPolynomial V F) else 0
  refine ⟨b, fun a => ?_, fun m hm => ?_⟩
  · dsimp only [b]; split_ifs with h
    · exact hS₀ _ (B ⟨a, h⟩).2
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · have hm_mem : (⟨m, hm⟩ : S₀) ∈ (⊤ : Submodule F S₀) := Submodule.mem_top
    rw [← B.span_eq] at hm_mem
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm_mem
    have hm_eq : m = ∑ j : Fin (Module.finrank F S₀), f j • (B j : MvPolynomial V F) := by
      simpa [Finsupp.sum_fintype] using (congrArg Subtype.val hf).symm
    rw [hm_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (f j) ?_
    have hj : (j : ℕ) < 3 := lt_of_lt_of_le j.isLt hdim
    have hbeq : (B j : MvPolynomial V F) = b ⟨j, hj⟩ := by
      dsimp only [b]; split_ifs with h <;> [rfl; exact absurd j.isLt h]
    rw [hbeq]
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

private lemma list_affine_filter_deg_one {F V : Type*} [Field F]
    (L : List (MvPolynomial V F)) (h0 : ∀ u ∈ L, u ≠ 0) (h1 : ∀ u ∈ L, u.totalDegree ≤ 1) :
    ∃ c : F, c ≠ 0 ∧
      L.prod = MvPolynomial.C c * (L.filter (fun u => decide (u.totalDegree = 1))).prod ∧
      (L.filter (fun u => decide (u.totalDegree = 1))).length = L.prod.totalDegree := by
  induction L with
  | nil => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | cons u L ih =>
    have hu0 : u ≠ 0 := h0 u (by simp)
    have hu1 : u.totalDegree ≤ 1 := h1 u (by simp)
    have hL0 : ∀ w ∈ L, w ≠ 0 := fun w hw => h0 w (by simp [hw])
    have hLp : L.prod ≠ 0 := List.prod_ne_zero (fun hmem => hL0 0 hmem rfl)
    obtain ⟨c, hc0, hprod, hlen⟩ := ih hL0 (fun w hw => h1 w (by simp [hw]))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu1 with hd0 | hd1
    · have huC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hu_c0 : u.coeff 0 ≠ 0 := fun hz => hu0 (by rw [huC, hz, map_zero])
      refine ⟨u.coeff 0 * c, mul_ne_zero hu_c0 hc0, ?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simp [hd0]), List.prod_cons, hprod, map_mul, mul_assoc]
        congr 1
      · rw [List.filter_cons_of_neg (by simp [hd0]), hlen, List.prod_cons,
          totalDegree_mul_eq hu0 hLp, hd0, zero_add]
    · refine ⟨c, hc0, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simp [hd1]), List.prod_cons, hprod, List.prod_cons]; ring
      · rw [List.filter_cons_of_pos (by simp [hd1]), List.length_cons, hlen, List.prod_cons,
          totalDegree_mul_eq hu0 hLp, hd1]; omega

private lemma list_prod_affine_homogeneousComponent_two {F V : Type*} [Field F]
    (S₀ : Submodule F (MvPolynomial V F))
    (L : List (MvPolynomial V F)) (hL1 : ∀ u ∈ L, u.totalDegree ≤ 1)
    (hL_mem : ∀ u ∈ L, MvPolynomial.homogeneousComponent 1 u ∈ S₀) :
    (∃ c : F, MvPolynomial.homogeneousComponent 0 L.prod = MvPolynomial.C c) ∧
      MvPolynomial.homogeneousComponent 1 L.prod ∈ S₀ ∧
      MvPolynomial.homogeneousComponent 2 L.prod ∈
        Submodule.span F { p | ∃ m₁ ∈ S₀, ∃ m₂ ∈ S₀, p = m₁ * m₂ } := by
  classical
  induction L with
  | nil =>
    refine ⟨⟨1, by simp⟩, ?_, ?_⟩
    · rw [List.prod_nil, MvPolynomial.homogeneousComponent_eq_zero 1 1 (by simp)]; exact S₀.zero_mem
    · rw [List.prod_nil, MvPolynomial.homogeneousComponent_eq_zero 2 1 (by simp)]; exact Submodule.zero_mem _
  | cons u L ih =>
    have hu1 : u.totalDegree ≤ 1 := hL1 u (by simp)
    have hu_mem : MvPolynomial.homogeneousComponent 1 u ∈ S₀ := hL_mem u (by simp)
    obtain ⟨⟨cP, hcP⟩, hP1, hP2⟩ := ih (fun w hw => hL1 w (by simp [hw])) (fun w hw => hL_mem w (by simp [hw]))
    let a₀ : F := u.coeff 0
    let u₁ : MvPolynomial V F := MvPolynomial.homogeneousComponent 1 u
    have hu₁_hom : u₁.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 u
    have hu_eq : u = MvPolynomial.C a₀ + u₁ := by
      have hs := MvPolynomial.sum_homogeneousComponent u
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu1 with h0 | h1
      · rw [h0, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero] at hs
        rw [show u₁ = 0 from MvPolynomial.homogeneousComponent_eq_zero 1 u (by omega), add_zero, ← hs]
      · rw [h1, Finset.sum_range_succ, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero] at hs
        exact hs.symm
    have hmul : u * L.prod = a₀ • L.prod + u₁ * L.prod := by
      rw [hu_eq, add_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hhm0 : MvPolynomial.homogeneousComponent 0 (u₁ * L.prod) = 0 := by
      rw [← MvPolynomial.sum_homogeneousComponent L.prod, Finset.mul_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => (MvPolynomial.homogeneousComponent_of_mem
        (hu₁_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous i L.prod))).trans
        (ite_eq_right (by omega))
    have hhm_succ : ∀ k : ℕ, MvPolynomial.homogeneousComponent (k + 1) (u₁ * L.prod) =
        u₁ * MvPolynomial.homogeneousComponent k L.prod := by
      intro k
      conv_lhs => arg 2; rw [← MvPolynomial.sum_homogeneousComponent L.prod, Finset.mul_sum]
      rw [map_sum]
      by_cases hk : k ≤ L.prod.totalDegree
      · rw [Finset.sum_eq_single k]
        · exact MvPolynomial.homogeneousComponent_eq_self
            (by rw [add_comm]; exact hu₁_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous k L.prod))
        · intro i _ hik
          exact (MvPolynomial.homogeneousComponent_of_mem
            (hu₁_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous i L.prod))).trans
            (ite_eq_right (by omega))
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
      · rw [MvPolynomial.homogeneousComponent_eq_zero k L.prod (lt_of_not_ge hk), mul_zero]
        exact Finset.sum_eq_zero fun i hi => (MvPolynomial.homogeneousComponent_of_mem
          (hu₁_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous i L.prod))).trans
          (ite_eq_right (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega))
    rw [List.prod_cons, hmul]
    refine ⟨⟨a₀ * cP, ?_⟩, ?_, ?_⟩
    · rw [map_add, map_smul, hcP, hhm0, add_zero, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul]
    · rw [map_add, map_smul, hhm_succ 0, hcP, mul_comm, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      exact S₀.add_mem (S₀.smul_mem _ hP1) (S₀.smul_mem _ hu_mem)
    · rw [map_add, map_smul, hhm_succ 1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hP2)
        (Submodule.subset_span ⟨u₁, hu_mem, MvPolynomial.homogeneousComponent 1 L.prod, hP1, rfl⟩)

private lemma list_perm_filter_not {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · simp only [List.filter_cons, hpa, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact List.Perm.cons a ih

private lemma forall₂_associated_filter_length {R : Type*} [CommMonoidWithZero R]
    (P : R → Bool) (hP : ∀ x y, Associated x y → P x = P y)
    {A B : List R} (h : List.Forall₂ Associated A B) :
    (A.filter P).length = (B.filter P).length := by
  induction h with
  | nil => simp
  | @cons a b _ _ hab _ ih =>
    have heq := hP a b hab
    cases hpa : P a
    · have hpb : P b = false := by rw [← heq, hpa]
      simp [hpa, hpb, ih]
    · have hpb : P b = true := by rw [← heq, hpa]
      simp [hpa, hpb, ih]

private lemma list_prod_partition_by_reps {α R : Type*} [CommMonoid R]
    (P : α → R → Bool) (reps : List α) (L : List R)
    (hcov : ∀ u ∈ L, ∃ g ∈ reps, P g u = true)
    (hdisj : reps.Pairwise (fun g₁ g₂ => ∀ u, ¬ (P g₁ u = true ∧ P g₂ u = true))) :
    L.prod = (reps.map fun g => (L.filter (P g)).prod).prod := by
  classical
  induction reps generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons u _ => obtain ⟨g, hg, _⟩ := hcov u (by simp); simp at hg
  | cons g reps ih =>
    have hpw := List.pairwise_cons.mp hdisj
    have hprod_split : L.prod = (L.filter (P g)).prod * (L.filter (fun x => !P g x)).prod := by
      simpa [List.prod_append] using (list_perm_filter_not (P g) L).prod_eq
    have hcov_rest : ∀ u ∈ L.filter (fun x => !P g x), ∃ g' ∈ reps, P g' u = true := by
      intro u hu
      obtain ⟨huL, hung⟩ := List.mem_filter.mp hu
      obtain ⟨g', hg', hpg'⟩ := hcov u huL
      rcases List.mem_cons.mp hg' with rfl | hmem
      · simp [hpg'] at hung
      · exact ⟨g', hmem, hpg'⟩
    have hih := ih (L.filter (fun x => !P g x)) hcov_rest hpw.2
    have hmap : reps.map (fun g' => ((L.filter (fun x => !P g x)).filter (P g')).prod) =
        reps.map (fun g' => (L.filter (P g')).prod) := by
      refine List.map_congr_left fun g' hg' => ?_
      congr 1
      rw [List.filter_filter]
      refine List.filter_congr fun u _ => ?_
      by_cases hpu : P g' u = true
      · have hng : P g u ≠ true := fun hg => hpw.1 g' hg' u ⟨hg, hpu⟩
        simp [hpu, hng]
      · simp [hpu]
    rw [hprod_split, hih, hmap, List.map_cons, List.prod_cons]

private lemma affine_factor_shift {F V : Type*} [Field F]
    {u l₀ : MvPolynomial V F} (hu1 : u.totalDegree = 1)
    (hass : Associated (MvPolynomial.homogeneousComponent 1 u) l₀) :
    ∃ c a : F, c ≠ 0 ∧ u = MvPolynomial.C c * (l₀ + MvPolynomial.C a) := by
  obtain ⟨c', hc'0, hce⟩ := associated_of_isHomogeneous_one_iff.mp hass.symm
  have hsum := MvPolynomial.sum_homogeneousComponent u
  rw [hu1, Finset.sum_range_succ, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero] at hsum
  have hce' : MvPolynomial.homogeneousComponent 1 u = MvPolynomial.C c' * l₀ := by
    rw [hce, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  refine ⟨c', c'⁻¹ * u.coeff 0, hc'0, ?_⟩
  conv_lhs => rw [← hsum]
  rw [hce', mul_add, ← map_mul, show c' * (c'⁻¹ * u.coeff 0) = u.coeff 0 by
    simp [← mul_assoc, mul_inv_cancel₀ hc'0], add_comm]

private lemma affine_list_top {F V : Type*} [Field F]
    {L : List (MvPolynomial V F)} {c : F} (hc : c ≠ 0)
    (hL1 : ∀ u ∈ L, u.totalDegree = 1) :
    (MvPolynomial.C c * L.prod).totalDegree = L.length ∧
    MvPolynomial.homogeneousComponent L.length (MvPolynomial.C c * L.prod) =
      MvPolynomial.C c * (L.map (MvPolynomial.homogeneousComponent 1)).prod := by
  have hLne : ∀ u ∈ L, u ≠ 0 := fun u hu h0 => by have := hL1 u hu; simp [h0] at this
  have hsum : (L.map MvPolynomial.totalDegree).sum = L.length := by
    have : L.map MvPolynomial.totalDegree = List.replicate L.length 1 :=
      List.ext_get (by simp) fun i h1 _ => by simpa using hL1 _ (List.get_mem L ⟨i, by simpa using h1⟩)
    rw [this, List.sum_replicate, smul_eq_mul, mul_one]
  have hLdeg : L.prod.totalDegree = L.length := (totalDegree_list_prod_eq L hLne).trans hsum
  have hLp_ne : L.prod ≠ 0 := List.prod_ne_zero fun h0 => hLne 0 h0 rfl
  have hCne : (MvPolynomial.C c : MvPolynomial V F) ≠ 0 := by simp [hc]
  have htop := homogeneousComponent_top_mul (MvPolynomial.C c) L.prod
  have hhomC : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C c : MvPolynomial V F) =
      MvPolynomial.C c :=
    MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C V c)
  rw [MvPolynomial.totalDegree_C, zero_add, hLdeg, hhomC] at htop
  have htopL := homogeneousComponent_top_list_prod L hLne
  rw [hsum] at htopL
  have hmap : L.map (fun u => MvPolynomial.homogeneousComponent u.totalDegree u) =
      L.map (MvPolynomial.homogeneousComponent 1) :=
    List.map_congr_left fun u hu => by rw [hL1 u hu]
  refine ⟨?_, ?_⟩
  · rw [totalDegree_mul_eq hCne hLp_ne, MvPolynomial.totalDegree_C, zero_add, hLdeg]
  · rw [htop, htopL, hmap]

private lemma linear_shift_prod_top {F V : Type*} [Field F] {m₀ : ℕ}
    {g : MvPolynomial V F} (hg1 : g.IsHomogeneous 1) (hg0 : g ≠ 0) (a : Fin m₀ → F) :
    (∏ j : Fin m₀, (g + MvPolynomial.C (a j))).totalDegree = m₀ ∧
    MvPolynomial.homogeneousComponent m₀ (∏ j : Fin m₀, (g + MvPolynomial.C (a j))) = g ^ m₀ := by
  have hfac : ∀ j : Fin m₀, (g + MvPolynomial.C (a j)).totalDegree = 1 ∧
      MvPolynomial.homogeneousComponent 1 (g + MvPolynomial.C (a j)) = g := fun j => by
    have hdeg1 : (g + MvPolynomial.C (a j)).totalDegree = 1 := by
      rw [add_comm, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt
        (by rw [MvPolynomial.totalDegree_C, hg1.totalDegree hg0]; omega), hg1.totalDegree hg0]
    exact ⟨hdeg1, by rw [map_add, MvPolynomial.homogeneousComponent_eq_self hg1,
      MvPolynomial.homogeneousComponent_eq_zero 1 (MvPolynomial.C (a j)) (by simp), add_zero]⟩
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin m₀)), g + MvPolynomial.C (a j) ≠ 0 :=
    fun j _ h0 => by have := (hfac j).1; simp [h0] at this
  have hsum_m₀ : ∑ j : Fin m₀, (g + MvPolynomial.C (a j)).totalDegree = m₀ := by
    simp [fun j => (hfac j).1]
  refine ⟨(totalDegree_finset_prod_eq Finset.univ _ hne).trans hsum_m₀, ?_⟩
  have htop_f := homogeneousComponent_top_finset_prod Finset.univ (fun j => g + MvPolynomial.C (a j)) hne
  rw [hsum_m₀] at htop_f
  refine htop_f.trans ((Finset.prod_congr rfl fun j _ => ?_).trans
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]))
  rw [(hfac j).1]
  exact (hfac j).2

private lemma affine_prod_eq_of_diff_le_two {F V : Type*} [Field F]
    {P₀ P_k : MvPolynomial V F} {L₀ L_k : List (MvPolynomial V F)} {c₀ c_k : F}
    (hc₀ : c₀ ≠ 0) (hc_k : c_k ≠ 0)
    (hL₀1 : ∀ u ∈ L₀, u.totalDegree = 1) (hL_k1 : ∀ u ∈ L_k, u.totalDegree = 1)
    (hP₀ : P₀ = MvPolynomial.C c₀ * L₀.prod) (hP_k : P_k = MvPolynomial.C c_k * L_k.prod)
    (hD3 : 3 ≤ L₀.length)
    (hP_top : MvPolynomial.homogeneousComponent L₀.length P_k =
      MvPolynomial.homogeneousComponent L₀.length P₀)
    (hdiff : (P_k - P₀).totalDegree ≤ 2)
    (hdim4 : 4 ≤ Module.finrank F (Submodule.span F
      { ℓ | ℓ ∈ L₀.map (MvPolynomial.homogeneousComponent 1) })) :
    P_k = P₀ := by
  classical
  let D := L₀.length
  let hom1 : MvPolynomial V F → MvPolynomial V F := MvPolynomial.homogeneousComponent 1
  let M₀ := L₀.map hom1
  let M_k := L_k.map hom1
  have hL₀ne : ∀ u ∈ L₀, u ≠ 0 := fun u hu h0 => by have := hL₀1 u hu; simp [h0] at this
  have hL_kne : ∀ u ∈ L_k, u ≠ 0 := fun u hu h0 => by have := hL_k1 u hu; simp [h0] at this
  have hM : ∀ (L : List (MvPolynomial V F)), (∀ u ∈ L, u.totalDegree = 1) →
      ∀ ℓ ∈ L.map hom1, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 := by
    intro L hL1 ℓ hℓ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
    have hune : u ≠ 0 := fun h0 => by have := hL1 u hu; simp [h0] at this
    exact ⟨MvPolynomial.homogeneousComponent_isHomogeneous 1 u,
      by have := homogeneousComponent_top_ne_zero hune; rwa [hL1 u hu] at this⟩
  have hM₀ := hM L₀ hL₀1
  have hM_k := hM L_k hL_k1
  obtain ⟨hP₀_deg, hP₀_top⟩ := affine_list_top hc₀ hL₀1
  rw [← hP₀] at hP₀_deg hP₀_top
  have hP₀_top_ne : MvPolynomial.homogeneousComponent D P₀ ≠ 0 := by
    rw [hP₀_top]
    exact mul_ne_zero (by simp [hc₀]) (List.prod_ne_zero fun h0 => (hM₀ 0 h0).2 rfl)
  have hL_k_len : L_k.length = D := by
    obtain ⟨hPk_deg, _⟩ := affine_list_top hc_k hL_k1
    rw [← hP_k] at hPk_deg
    have hPk_ne : MvPolynomial.homogeneousComponent D P_k ≠ 0 := hP_top ▸ hP₀_top_ne
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hPk_ne (MvPolynomial.homogeneousComponent_eq_zero D P_k (by omega))
    · have hd : (P_k - P₀).totalDegree = P_k.totalDegree := by
        rw [sub_eq_add_neg, add_comm]
        exact MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt
          (by rw [MvPolynomial.totalDegree_neg, hP₀_deg]; omega)
      omega
  obtain ⟨_, hP_k_top⟩ := affine_list_top hc_k hL_k1
  rw [← hP_k, hL_k_len] at hP_k_top
  have hass_prod : Associated M_k.prod M₀.prod := by
    refine ⟨⟨MvPolynomial.C (c_k * c₀⁻¹), MvPolynomial.C (c₀ * c_k⁻¹),
      by rw [← map_mul, show (c_k * c₀⁻¹) * (c₀ * c_k⁻¹) = 1 by field_simp, map_one],
      by rw [← map_mul, show (c₀ * c_k⁻¹) * (c_k * c₀⁻¹) = 1 by field_simp, map_one]⟩, ?_⟩
    have heq := hP_top; rw [hP_k_top, hP₀_top] at heq
    calc M_k.prod * MvPolynomial.C (c_k * c₀⁻¹)
        = MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c_k * M_k.prod) := by rw [map_mul]; ring
      _ = MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * M₀.prod) := by rw [heq]
      _ = M₀.prod := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
  have hM₀_prime : ∀ ℓ ∈ M₀, Prime ℓ := fun ℓ hℓ =>
    mvPolynomial_prime_of_totalDegree_one ((hM₀ ℓ hℓ).1.totalDegree (hM₀ ℓ hℓ).2)
  have hM_k_prime : ∀ ℓ ∈ M_k, Prime ℓ := fun ℓ hℓ =>
    mvPolynomial_prime_of_totalDegree_one ((hM_k ℓ hℓ).1.totalDegree (hM_k ℓ hℓ).2)
  obtain ⟨B', hperm_B', hfa_B'⟩ := associated_list_prod_prime_perm hM_k_prime hM₀_prime hass_prod
  obtain ⟨reps, hreps_mem, hreps_pw, hreps_cov⟩ := dedupAssoc_exists M₀ hM₀
  have hreps_cov_k : ∀ u ∈ L_k, ∃ g ∈ reps, Associated (hom1 u) g := by
    intro u hu
    have huM : hom1 u ∈ M_k := List.mem_map_of_mem hu
    obtain ⟨ℓ, hℓM₀, w, hℓw⟩ := prime_dvd_list_prod (hM_k_prime _ huM)
      (dvd_trans (List.dvd_prod huM) hass_prod.dvd)
    rcases (hM₀_prime ℓ hℓM₀).irreducible.isUnit_or_isUnit hℓw with huu | hwu
    · exact absurd huu (hM_k_prime _ huM).not_isUnit
    · obtain ⟨uc, huc⟩ := hwu
      obtain ⟨g, hgr, hℓg⟩ := hreps_cov ℓ hℓM₀
      exact ⟨g, hgr, Associated.trans ⟨uc, by rw [hℓw, huc]⟩ hℓg⟩
  have hclass_ass : ∀ g ∈ reps, ∃ α : F, α ≠ 0 ∧
      (L_k.filter (fun u => decide (Associated (hom1 u) g))).prod =
        MvPolynomial.C α * (L₀.filter (fun u => decide (Associated (hom1 u) g))).prod := by
    intro g hg
    obtain ⟨hg1, hg0⟩ := hreps_mem g hg
    let p_g : MvPolynomial V F → Bool := fun u => decide (Associated (hom1 u) g)
    let L_in0 := L₀.filter p_g
    let L_out0 := L₀.filter (fun u => !p_g u)
    let m₀ := L_in0.length
    have hm₀_eq : (L_k.filter p_g).length = m₀ := by
      let q_g : MvPolynomial V F → Bool := fun x => decide (Associated x g)
      have hq_inv : ∀ x y : MvPolynomial V F, Associated x y → q_g x = q_g y := fun x y hxy => by
        simp only [q_g, decide_eq_decide]; exact ⟨fun h1 => hxy.symm.trans h1, fun h1 => hxy.trans h1⟩
      have h1 : (L_k.filter p_g).length = (M_k.filter q_g).length := by
        simp [p_g, q_g, M_k, List.filter_map, Function.comp_def]
      have h2 : m₀ = (M₀.filter q_g).length := by
        simp [m₀, L_in0, p_g, q_g, M₀, List.filter_map, Function.comp_def]
      rw [h1, h2, forall₂_associated_filter_length q_g hq_inv hfa_B', (hperm_B'.filter _).length_eq]
    have hmD : m₀ + 3 ≤ D := by
      have hlen_sum : L_in0.length + L_out0.length = D := by
        simpa [L_in0, L_out0, D] using (list_perm_filter_not p_g L₀).length_eq.symm
      by_contra hlt
      have hout_le : L_out0.length ≤ 2 := by omega
      let s_bset : Finset (MvPolynomial V F) := insert g (L_out0.map hom1).toFinset
      have hle_span : Submodule.span F { ℓ | ℓ ∈ M₀ } ≤
          Submodule.span F (s_bset : Set (MvPolynomial V F)) := by
        rw [Submodule.span_le]
        intro ℓ hℓ
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
        by_cases hpu : p_g u = true
        · obtain ⟨c, _, hc⟩ := associated_of_isHomogeneous_one_iff.mp (of_decide_eq_true hpu).symm
          rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span (by simp [s_bset]))
        · exact Submodule.subset_span (by simp [s_bset]; exact Or.inr ⟨u, List.mem_filter.mpr ⟨hu, by simp [hpu]⟩, rfl⟩)
      have : Module.Finite F (Submodule.span F (s_bset : Set (MvPolynomial V F))) :=
        Module.Finite.span_of_finite F s_bset.finite_toSet
      have hdim_le : Module.finrank F (Submodule.span F { ℓ | ℓ ∈ M₀ }) ≤ 3 :=
        (Submodule.finrank_mono hle_span).trans ((finrank_span_finset_le_card s_bset).trans
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans (by simp; omega)))))
      exact absurd hdim4 (by exact not_le.mpr (lt_of_le_of_lt hdim_le (by decide)))
    have hsplit : ∀ (L : List (MvPolynomial V F)) (c_L : F) (hc_L : c_L ≠ 0)
        (hL1 : ∀ u ∈ L, u.totalDegree = 1) (hlenL : L.length = D) (hlen_in : (L.filter p_g).length = m₀),
        ∃ (c_in : F) (a_in : Fin m₀ → F) (R : MvPolynomial V F),
          c_in ≠ 0 ∧ R.totalDegree = D - m₀ ∧
          (L.filter p_g).prod = MvPolynomial.C c_in * ∏ j : Fin m₀, (g + MvPolynomial.C (a_in j)) ∧
          MvPolynomial.C c_L * L.prod = (∏ j : Fin m₀, (g + MvPolynomial.C (a_in j))) * R ∧
          MvPolynomial.homogeneousComponent (D - m₀) R =
            MvPolynomial.C (c_L * c_in) * ((L.filter (fun u => !p_g u)).map hom1).prod := by
      intro L c_L hc_L hL1 hlenL hlen_in
      let Lin := L.filter p_g; let Lout := L.filter (fun u => !p_g u)
      have hpermL := list_perm_filter_not p_g L
      have hLin_shift : ∀ u ∈ Lin, ∃ c a : F, c ≠ 0 ∧ u = MvPolynomial.C c * (g + MvPolynomial.C a) :=
        fun u hu => affine_factor_shift (hL1 u (List.mem_filter.mp hu).1) (of_decide_eq_true (List.mem_filter.mp hu).2)
      choose cu au hcu0 hcu_eq using fun j : Fin Lin.length => hLin_shift (Lin[j]) (List.get_mem Lin j)
      let e : Fin m₀ ≃ Fin Lin.length := finCongr hlen_in.symm
      let c_in := ∏ j : Fin Lin.length, cu j
      let a_in : Fin m₀ → F := au ∘ e
      have hc_in0 : c_in ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hcu0 j
      have hLin_m₀ : Lin.prod = MvPolynomial.C c_in * ∏ j : Fin m₀, (g + MvPolynomial.C (a_in j)) := by
        have h1 : Lin.prod = MvPolynomial.C c_in * ∏ j : Fin Lin.length, (g + MvPolynomial.C (au j)) := by
          calc Lin.prod = ∏ j : Fin Lin.length, Lin[j] := by rw [← List.prod_ofFn]; simp
            _ = ∏ j : Fin Lin.length, (MvPolynomial.C (cu j) * (g + MvPolynomial.C (au j))) :=
                  Finset.prod_congr rfl fun j _ => hcu_eq j
            _ = MvPolynomial.C c_in * ∏ j : Fin Lin.length, (g + MvPolynomial.C (au j)) := by
                  rw [Finset.prod_mul_distrib, map_prod]
        rw [h1]; congr 1
        exact (Fintype.prod_equiv e (fun j => g + MvPolynomial.C (a_in j))
          (fun j => g + MvPolynomial.C (au j)) fun _ => rfl).symm
      have hLout_1 : ∀ u ∈ Lout, u.totalDegree = 1 := fun u hu => hL1 u (List.mem_filter.mp hu).1
      have hLout_len : Lout.length = D - m₀ := by
        have := hpermL.length_eq; simp only [List.length_append] at this
        have : m₀ + Lout.length = D := by rw [← hlen_in, ← hlenL]; exact this.symm
        omega
      obtain ⟨hRdeg, hRtop⟩ := affine_list_top (mul_ne_zero hc_L hc_in0) hLout_1
      refine ⟨c_in, a_in, MvPolynomial.C (c_L * c_in) * Lout.prod, hc_in0, ?_, hLin_m₀, ?_, ?_⟩
      · rwa [hLout_len] at hRdeg
      · calc MvPolynomial.C c_L * L.prod = MvPolynomial.C c_L * (Lin.prod * Lout.prod) := by
              simpa [List.prod_append] using congrArg (MvPolynomial.C c_L * ·) hpermL.prod_eq
          _ = (∏ j : Fin m₀, (g + MvPolynomial.C (a_in j))) * (MvPolynomial.C (c_L * c_in) * Lout.prod) := by
              rw [hLin_m₀, map_mul]; ring
      · rwa [hLout_len] at hRtop
    obtain ⟨c_in0, a_in0, R₀, hc_in0, hR₀_deg, hLin0_prod, hP₀_split, hR₀_top⟩ := hsplit L₀ c₀ hc₀ hL₀1 rfl rfl
    obtain ⟨c_ink, a_ink, R_k, hc_ink, hRk_deg, hLink_prod, hPk_split, _⟩ := hsplit L_k c_k hc_k hL_k1 hL_k_len hm₀_eq
    have hR_top_eq : MvPolynomial.homogeneousComponent (D - m₀) R_k =
        MvPolynomial.homogeneousComponent (D - m₀) R₀ := by
      have hD_add : D = m₀ + (D - m₀) := (Nat.add_sub_cancel' (by omega)).symm
      have htk := linear_shift_prod_top hg1 hg0 a_ink
      have ht0 := linear_shift_prod_top hg1 hg0 a_in0
      have hPk_d := homogeneousComponent_top_mul (∏ j : Fin m₀, (g + MvPolynomial.C (a_ink j))) R_k
      have hP0_d := homogeneousComponent_top_mul (∏ j : Fin m₀, (g + MvPolynomial.C (a_in0 j))) R₀
      rw [htk.1, hRk_deg, ← hD_add, ← hPk_split, ← hP_k, htk.2] at hPk_d
      rw [ht0.1, hR₀_deg, ← hD_add, ← hP₀_split, ← hP₀, ht0.2] at hP0_d
      exact mul_left_cancel₀ (pow_ne_zero m₀ hg0) (hPk_d.symm.trans (hP_top.trans hP0_d))
    have hndvd : ¬ g ∣ MvPolynomial.homogeneousComponent (D - m₀) R₀ := by
      rw [hR₀_top]
      intro hdvd
      have hg_prime : Prime g := mvPolynomial_prime_of_totalDegree_one (hg1.totalDegree hg0)
      rcases hg_prime.dvd_or_dvd hdvd with hC | hL
      · have hcu : IsUnit (MvPolynomial.C (c₀ * c_in0) : MvPolynomial V F) :=
          ⟨⟨MvPolynomial.C (c₀ * c_in0), MvPolynomial.C (c₀ * c_in0)⁻¹,
            by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero hc₀ hc_in0), map_one],
            by rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero hc₀ hc_in0), map_one]⟩, rfl⟩
        exact hg_prime.not_isUnit (isUnit_of_dvd_unit hC hcu)
      · obtain ⟨ℓ, hℓmem, hgdvd⟩ := prime_dvd_list_prod hg_prime hL
        obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp hℓmem
        have hw_out := List.mem_filter.mp hw_mem
        have hw_prime : Prime (hom1 w) := hM₀_prime _ (List.mem_map_of_mem hw_out.1)
        obtain ⟨q', hq'⟩ := hgdvd
        rcases hw_prime.irreducible.isUnit_or_isUnit hq' with hgu | hqu
        · exact absurd hgu hg_prime.not_isUnit
        · obtain ⟨uc, huc⟩ := hqu
          have hfalse : p_g w = true := decide_eq_true (Associated.symm ⟨uc, by rw [hq', huc]⟩)
          simp [hfalse] at hw_out
    have huniq := direct_psi_factor_uniqueness hg1 hg0 hdiff hmD (hP_k.trans hPk_split)
      (hP₀.trans hP₀_split) hRk_deg.le hR₀_deg.le hR_top_eq (hR_top_eq ▸ hndvd)
    refine ⟨c_ink * c_in0⁻¹, mul_ne_zero hc_ink (inv_ne_zero hc_in0), ?_⟩
    have hsc : (MvPolynomial.C c_ink : MvPolynomial V F) =
        MvPolynomial.C (c_ink * c_in0⁻¹) * MvPolynomial.C c_in0 := by
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hc_in0, mul_one]
    rw [hLink_prod, hLin0_prod, huniq, hsc, mul_assoc]
  have hpart_ass : ∀ (rs : List (MvPolynomial V F)), (∀ g ∈ rs, g ∈ reps) →
      ∃ α : F, α ≠ 0 ∧ (rs.map fun g => (L_k.filter (fun u => decide (Associated (hom1 u) g))).prod).prod =
        MvPolynomial.C α * (rs.map fun g => (L₀.filter (fun u => decide (Associated (hom1 u) g))).prod).prod := by
    intro rs hrs
    induction rs with
    | nil => exact ⟨1, one_ne_zero, by simp⟩
    | cons g rs ih =>
      obtain ⟨αg, hαg0, hαg⟩ := hclass_ass g (hrs g (by simp))
      obtain ⟨αr, hαr0, hαr⟩ := ih fun g' hg' => hrs g' (by simp [hg'])
      refine ⟨αg * αr, mul_ne_zero hαg0 hαr0, ?_⟩
      simp only [List.map_cons, List.prod_cons, hαg, hαr, map_mul]; ring
  obtain ⟨α_all, _, hα_all⟩ := hpart_ass reps fun _ hg => hg
  have hdisj : reps.Pairwise (fun g₁ g₂ => ∀ u, ¬ (decide (Associated (hom1 u) g₁) = true ∧
      decide (Associated (hom1 u) g₂) = true)) :=
    hreps_pw.imp fun hne u ⟨h1, h2⟩ => hne ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
  have hL_eq : L_k.prod = MvPolynomial.C α_all * L₀.prod := by
    rw [list_prod_partition_by_reps _ reps L_k
          (fun u hu => by obtain ⟨g, hgr, hass⟩ := hreps_cov_k u hu; exact ⟨g, hgr, decide_eq_true hass⟩) hdisj,
        list_prod_partition_by_reps _ reps L₀
          (fun u hu => by obtain ⟨g, hgr, hass⟩ := hreps_cov (hom1 u) (List.mem_map_of_mem hu); exact ⟨g, hgr, decide_eq_true hass⟩) hdisj]
    exact hα_all
  let β := c_k * α_all * c₀⁻¹
  have hP_rel : P_k = MvPolynomial.C β * P₀ := by
    have hCβ : (MvPolynomial.C c_k : MvPolynomial V F) * MvPolynomial.C α_all =
        MvPolynomial.C β * MvPolynomial.C c₀ := by
      rw [← map_mul, ← map_mul, show c_k * α_all = β * c₀ by simp [β, mul_assoc, inv_mul_cancel₀ hc₀]]
    rw [hP_k, hP₀, hL_eq, ← mul_assoc, hCβ, mul_assoc]
  have htop_β := hP_top
  rw [hP_rel, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul] at htop_β
  have hβ1 : β = 1 := by
    conv_rhs at htop_β => rw [← one_smul F (MvPolynomial.homogeneousComponent D P₀)]
    exact smul_left_injective F hP₀_top_ne htop_β
  rw [hP_rel, hβ1, map_one, one_mul]

/-- Reversed polynomial homogenization `revPoly d p = ∑_{i=0}^d hom(d - i)(p) * t^i` in `R[t]`
    where `R = MvPolynomial V F`. -/
noncomputable def revPoly {F V : Type*} [CommRing F] (d : ℕ) (p : MvPolynomial V F) :
    Polynomial (MvPolynomial V F) :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (MvPolynomial.homogeneousComponent (d - i) p) * Polynomial.X ^ i

private lemma revPoly_coeff {F V : Type*} [CommRing F] (d : ℕ) (p : MvPolynomial V F) (k : ℕ) :
    (revPoly d p).coeff k = if k ≤ d then MvPolynomial.homogeneousComponent (d - k) p else 0 := by
  classical
  simp only [revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun i _ hik => by simp [hik.symm])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)]
    simp
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hki : k ≠ i := fun h => hk (h ▸ hi_le)
    simp [hki]

private lemma revPoly_natDegree_le {F V : Type*} [CommRing F] (d : ℕ) (p : MvPolynomial V F) :
    (revPoly d p).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [revPoly_coeff, ite_eq_right (by omega)]

private lemma revPoly_add {F V : Type*} [CommRing F] (d : ℕ) (p q : MvPolynomial V F) :
    revPoly d (p + q) = revPoly d p + revPoly d q := by
  ext k; simp only [revPoly_coeff, Polynomial.coeff_add, map_add]; split_ifs <;> simp

private lemma revPoly_sub {F V : Type*} [CommRing F] (d : ℕ) (p q : MvPolynomial V F) :
    revPoly d (p - q) = revPoly d p - revPoly d q := by
  ext k; simp only [revPoly_coeff, Polynomial.coeff_sub, map_sub]; split_ifs <;> simp

private lemma revPoly_eq_zero_iff {F V : Type*} [CommRing F] {d : ℕ}
    {p : MvPolynomial V F} (hp : p.totalDegree ≤ d) :
    revPoly d p = 0 ↔ p = 0 := by
  constructor
  · intro h0
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha_le : a ≤ d := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hp
    have hc := congrArg (fun f : Polynomial (MvPolynomial V F) => f.coeff (d - a)) h0
    rw [revPoly_coeff, ite_eq_left (Nat.sub_le d a), Polynomial.coeff_zero,
      show d - (d - a) = a by omega] at hc
    exact hc
  · rintro rfl
    ext k; simp [revPoly_coeff]

private lemma revPoly_of_isHomogeneous {F V : Type*} [CommRing F] {d a : ℕ}
    {p : MvPolynomial V F} (hp : p.IsHomogeneous a) (ha : a ≤ d) :
    revPoly d p = Polynomial.C p * Polynomial.X ^ (d - a) := by
  have hcoeff : ∀ k : ℕ, (revPoly d p).coeff k = (Polynomial.C p * Polynomial.X ^ (d - a)).coeff k := by
    intro k
    rw [revPoly_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ d
    · rw [ite_eq_left hk]
      by_cases hka : k = d - a
      · subst hka
        rw [ite_eq_left rfl, show d - (d - a) = a by omega,
          MvPolynomial.homogeneousComponent_eq_self hp]
      · rw [ite_eq_right hka, MvPolynomial.homogeneousComponent_of_mem (n := a) hp,
          ite_eq_right (fun h => hka (by omega))]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk (by omega))]
  exact AddMonoidAlgebra.ext (Finsupp.ext hcoeff)

private lemma sum_homogeneousComponent_of_le {F V : Type*} [CommRing F] {d : ℕ}
    {p : MvPolynomial V F} (hp : p.totalDegree ≤ d) :
    ∑ a ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent a p = p := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun a _ hna => ?_
  have hlt : p.totalDegree < a := by simp only [Finset.mem_range, not_lt] at hna; omega
  exact MvPolynomial.homogeneousComponent_eq_zero a p hlt

private lemma revPoly_mul {F V : Type*} [CommRing F] {d₁ d₂ : ℕ}
    {p q : MvPolynomial V F} (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    revPoly (d₁ + d₂) (p * q) = revPoly d₁ p * revPoly d₂ q := by
  have hp_sum := sum_homogeneousComponent_of_le hp
  have hq_sum := sum_homogeneousComponent_of_le hq
  have hlin : ∀ {n : ℕ} (s : Finset ℕ) (f : ℕ → MvPolynomial V F),
      revPoly n (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly n (f i) := by
    intro n s f
    classical
    induction s using Finset.induction_on with
    | empty => ext k; simp [revPoly_coeff]
    | insert x s hx ih => rw [Finset.sum_insert hx, revPoly_add, ih, Finset.sum_insert hx]
  conv_lhs => rw [← hp_sum, ← hq_sum, Finset.sum_mul]
  conv_rhs => rw [← hp_sum, ← hq_sum]
  rw [hlin]
  have hr1 : revPoly d₁ (∑ a ∈ Finset.range (d₁ + 1), MvPolynomial.homogeneousComponent a p) =
      ∑ a ∈ Finset.range (d₁ + 1), revPoly d₁ (MvPolynomial.homogeneousComponent a p) := hlin _ _
  have hr2 : revPoly d₂ (∑ b ∈ Finset.range (d₂ + 1), MvPolynomial.homogeneousComponent b q) =
      ∑ b ∈ Finset.range (d₂ + 1), revPoly d₂ (MvPolynomial.homogeneousComponent b q) := hlin _ _
  rw [hr1, hr2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum, Finset.mul_sum, hlin]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha_le : a ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb_le : b ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hpa := MvPolynomial.homogeneousComponent_isHomogeneous a p
  have hqb := MvPolynomial.homogeneousComponent_isHomogeneous b q
  rw [revPoly_of_isHomogeneous (hpa.mul hqb) (Nat.add_le_add ha_le hb_le),
    revPoly_of_isHomogeneous hpa ha_le, revPoly_of_isHomogeneous hqb hb_le,
    Polynomial.C_mul, show d₁ + d₂ - (a + b) = (d₁ - a) + (d₂ - b) by omega, pow_add]
  ring

private lemma revPoly_X_pow_dvd_sub {F V : Type*} [CommRing F] {D : ℕ}
    {p q : MvPolynomial V F} (hD : 2 ≤ D) (hdiff : (p - q).totalDegree ≤ 2) :
    Polynomial.X ^ (D - 2) ∣ revPoly D p - revPoly D q := by
  rw [← revPoly_sub, Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [revPoly_coeff, ite_eq_left (by omega)]
  exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)

private lemma poly_X_pow_dvd_cancel_left {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} {f g : Polynomial R} (hf0 : f.coeff 0 ≠ 0) (hdvd : Polynomial.X ^ N ∣ f * g) :
    Polynomial.X ^ N ∣ g := by
  rw [Polynomial.X_pow_dvd_iff] at hdvd ⊢
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h0 := hdvd k hk
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, k)] at h0
    · exact (mul_eq_zero.mp h0).resolve_left hf0
    · rintro ⟨a, b⟩ hab hne
      have hab_eq : a + b = k := Finset.mem_antidiagonal.mp hab
      have ha_pos : 0 < a := by
        by_contra ha0
        exact hne (Prod.ext (by omega) (by omega))
      have hb_lt : b < k := by omega
      rw [ih b hb_lt (lt_trans hb_lt hk), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot

end PolyHelpers

/-! ## Section 3: Orbit 3a Non-Redundant `m ≤ 4`, `D ≤ 2`, High/Low Partition, & `xy ∤ Π` -/

section Orbit3aSetup

private lemma nonred_factor_totalDegree_lt {F : Type*} [Field F] {m : ℕ}
    (S : CircuitSeq F (Fin 7) m)
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x}))
    (k : Fin m) (_hk_ne : S.q k ≠ 0) (hu_ne : ∀ u ∈ S.factors k, u ≠ 0)
    {u : MvPolynomial (Fin 7) F} (hu : u ∈ S.factors k) :
    u.totalDegree < (S.q k).totalDegree := by
  classical
  by_contra hlt
  have hperm := List.perm_cons_erase hu
  have hsum : u.totalDegree + (((S.factors k).erase u).map MvPolynomial.totalDegree).sum =
      (S.q k).totalDegree := by
    rw [S.q_eq k, totalDegree_list_prod_eq _ hu_ne, (hperm.map _).sum_eq]
    simp
  have hrest0 : ∀ w ∈ (S.factors k).erase u, w.totalDegree = 0 := fun w hw => by
    have := List.single_le_sum (fun x _ => Nat.zero_le x) w.totalDegree (List.mem_map.mpr ⟨w, hw, rfl⟩)
    omega
  have h0 : ((S.factors k).erase u).prod.totalDegree = 0 := by
    rw [totalDegree_list_prod_eq _ (fun w hw => hu_ne w (List.mem_of_mem_erase hw))]
    exact List.sum_eq_zero fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hrest0 w hw
  let c : F := ((S.factors k).erase u).prod.coeff 0
  have hc : ((S.factors k).erase u).prod = MvPolynomial.C c :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hqk : S.q k = c • u := by
    rw [S.q_eq k, hperm.prod_eq, List.prod_cons, hc, mul_comm, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact hnonred k (hqk ▸ Submodule.smul_mem _ c (S.factors_mem k u hu))

private lemma orbit3a_coord_gate_nonred_bounds {F : Type*} [Field F] {m : ℕ}
    (S : CircuitSeq F (Fin 7) m)
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x})) :
    (∀ i : Fin m, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree) ∧
    (∀ i : Fin m, ∀ u ∈ S.factors i, u ≠ 0) := by
  have hq : ∀ i : Fin m, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree := fun i => by
    have h2 : 2 ≤ (S.q i).totalDegree := by
      by_contra hlt
      exact hnonred i (Submodule.span_mono Set.subset_union_left
        (mem_span_affineSet_of_totalDegree_le_one' (by omega)))
    exact ⟨fun h0 => by simp [h0] at h2, h2⟩
  refine ⟨hq, fun i u hu h0 => ?_⟩
  have hprod : (S.factors i).prod = 0 := List.prod_eq_zero (h0 ▸ hu)
  rw [← S.q_eq i] at hprod
  exact (hq i).1 hprod

private lemma orbit3a_coord_linearIndependent_v {F : Type*} [Field F]
    {m : ℕ} (S : CircuitSeq F (Fin 7) m) (hcomp : S.computes (List.ofFn (orbit3aCoordFun F))) :
    ∃ (aff : Fin 4 → MvPolynomial (Fin 7) F) (v : Fin 4 → Fin m → F),
      (∀ j, (aff j).totalDegree ≤ 1) ∧
      (∀ j, orbit3aCoordFun F j = aff j + ∑ i : Fin m, v j i • S.q i) ∧
      LinearIndependent F v := by
  classical
  have hspan_v : ∀ j : Fin 4, ∃ (aff : MvPolynomial (Fin 7) F) (v : Fin m → F),
      aff.totalDegree ≤ 1 ∧ orbit3aCoordFun F j = aff + ∑ i : Fin m, v i • S.q i := by
    intro j
    have hj := hcomp (orbit3aCoordFun F j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Submodule.span_union, Submodule.mem_sup] at hj
    obtain ⟨aff, haff, qpart, hqpart, hsum⟩ := hj
    have haff_deg : aff.totalDegree ≤ 1 := totalDegree_le_one_of_mem_span_affine_const
      (by rintro g (⟨c, rfl⟩ | ⟨i, rfl⟩) <;> simp) haff
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hqpart
    refine ⟨aff, fun i => f i, haff_deg, ?_⟩
    rw [← hsum, ← hf, Finsupp.sum_fintype]; intro; simp
  choose aff v haff_deg hv_eq using hspan_v
  refine ⟨aff, v, haff_deg, hv_eq, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hT0 : ∑ j : Fin 4, c j • orbit3aCoordFun F j =
      (∑ j : Fin 4, c j • aff j) + ∑ i : Fin m, (∑ j : Fin 4, c j * v j i) • S.q i := by
    calc ∑ j : Fin 4, c j • orbit3aCoordFun F j
        = ∑ j : Fin 4, c j • (aff j + ∑ i : Fin m, v j i • S.q i) :=
            Finset.sum_congr rfl fun j _ => by rw [hv_eq j]
      _ = (∑ j : Fin 4, c j • aff j) + ∑ j : Fin 4, ∑ i : Fin m, (c j * v j i) • S.q i := by
            simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      _ = (∑ j : Fin 4, c j • aff j) + ∑ i : Fin m, (∑ j : Fin 4, c j * v j i) • S.q i := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul]
  have hc0 : ∑ i : Fin m, (∑ j : Fin 4, c j * v j i) • S.q i = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      rw [hci, zero_smul]
  rw [hc0, add_zero] at hT0
  have hdeg1 : (∑ j : Fin 4, c j • orbit3aCoordFun F j).totalDegree ≤ 1 := by
    rw [hT0]
    exact le_trans (MvPolynomial.totalDegree_finsetSum _ _)
      (Finset.sup_le fun j _ => le_trans (MvPolynomial.totalDegree_smul_le _ _) (haff_deg j))
  have hhom2_zero : MvPolynomial.homogeneousComponent 2 (∑ j : Fin 4, c j • orbit3aCoordFun F j) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 2 _ (by omega)
  have hhom2 : (∑ j : Fin 4, c j • orbit3aCoordFun F j).IsHomogeneous 2 := by
    change _ ∈ MvPolynomial.homogeneousSubmodule (Fin 7) F 2
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (orbit3aCoordFun_isHomogeneous_two F j)
  rw [MvPolynomial.homogeneousComponent_eq_self hhom2] at hhom2_zero
  exact Fintype.linearIndependent_iff.mp (orbit3aCoord_linearIndependent) c hhom2_zero

private lemma deg_two_gate_factor_hom2 {F : Type*} [Field F] {m : ℕ}
    (S : CircuitSeq F (Fin 7) m)
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x}))
    (hq_ne : ∀ i : Fin m, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree)
    (hu_ne : ∀ i : Fin m, ∀ u ∈ S.factors i, u ≠ 0)
    (k : Fin m) (hk2 : (S.q k).totalDegree ≤ 2) :
    ∃ ℓ₁ ℓ₂ : MvPolynomial (Fin 7) F,
      ℓ₁.IsHomogeneous 1 ∧ ℓ₂.IsHomogeneous 1 ∧ MvPolynomial.homogeneousComponent 2 (S.q k) = ℓ₁ * ℓ₂ := by
  have hfac1 : ∀ u ∈ S.factors k, u.totalDegree ≤ 1 := fun u hu => by
    have hlt := nonred_factor_totalDegree_lt S hnonred k (hq_ne k).1 (hu_ne k) hu
    omega
  obtain ⟨c, hc0, hprod, hlen⟩ := list_affine_filter_deg_one (S.factors k) (hu_ne k) hfac1
  let L := (S.factors k).filter (fun u => decide (u.totalDegree = 1))
  have hq2 : (S.q k).totalDegree = 2 := le_antisymm hk2 (hq_ne k).2
  have hL2 : L.length = 2 := by rw [hlen, ← S.q_eq k, hq2]
  obtain ⟨u₁, u₂, hL_eq⟩ : ∃ u₁ u₂, L = [u₁, u₂] := by
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨d, L'⟩⟩⟩ <;> simp at hL2; exact ⟨a, b, rfl⟩
  have hL_deg : ∀ u ∈ L, u.totalDegree = 1 := fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
  have hu₁1 : u₁.totalDegree = 1 := hL_deg u₁ (by rw [hL_eq]; simp)
  have hu₂1 : u₂.totalDegree = 1 := hL_deg u₂ (by rw [hL_eq]; simp)
  have hq_eq : S.q k = (MvPolynomial.C c * u₁) * u₂ := by
    rw [S.q_eq k, hprod]; change MvPolynomial.C c * L.prod = _; rw [hL_eq]; simp [mul_assoc]
  have hcu1 : (MvPolynomial.C c * u₁).totalDegree = 1 := by
    have hu₁ne : u₁ ≠ 0 := fun h0 => by simp [h0] at hu₁1
    rw [totalDegree_mul_eq (by simp [hc0]) hu₁ne, MvPolynomial.totalDegree_C, zero_add, hu₁1]
  have htop := homogeneousComponent_top_mul (MvPolynomial.C c * u₁) u₂
  rw [hcu1, hu₂1, ← hq_eq] at htop
  exact ⟨MvPolynomial.homogeneousComponent 1 (MvPolynomial.C c * u₁),
    MvPolynomial.homogeneousComponent 1 u₂,
    MvPolynomial.homogeneousComponent_isHomogeneous 1 _,
    MvPolynomial.homogeneousComponent_isHomogeneous 1 _, htop⟩

private lemma orbit3a_subcase_deg_le_two {F : Type*} [Field F]
    {m : ℕ} (hm : m ≤ 5) (S : CircuitSeq F (Fin 7) m)
    (hcomp : S.computes (List.ofFn (orbit3aCoordFun F)))
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x}))
    (hdeg2 : ∀ i : Fin m, (S.q i).totalDegree ≤ 2) : False := by
  obtain ⟨hq_ne, hu_ne⟩ := orbit3a_coord_gate_nonred_bounds S hnonred
  choose ℓg mg hℓmg using fun i : Fin m =>
    deg_two_gate_factor_hom2 S hnonred hq_ne hu_ne i (hdeg2 i)
  let ℓ : Fin 5 → MvPolynomial (Fin 7) F := fun k => if hk : (k : ℕ) < m then ℓg ⟨k, hk⟩ else 0
  let r_m : Fin 5 → MvPolynomial (Fin 7) F := fun k => if hk : (k : ℕ) < m then mg ⟨k, hk⟩ else 0
  refine orbit3aCoord_c2_ge_six ℓ r_m (fun k => ?_) (fun j => ?_)
  · dsimp only [ℓ, r_m]; split_ifs with hk
    · exact ⟨(hℓmg ⟨k, hk⟩).1, (hℓmg ⟨k, hk⟩).2.1⟩
    · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _⟩
  · have hj_mem := hcomp (orbit3aCoordFun F j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hmap := Submodule.mem_map_of_mem
      (f := (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) 2)) hj_mem
    rw [Submodule.map_span, MvPolynomial.homogeneousComponent_eq_self
      (orbit3aCoordFun_isHomogeneous_two F j)] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨q, hq, rfl⟩
    rcases hq with haff | ⟨i, rfl⟩
    · have hq1 : q.totalDegree ≤ 1 := by rcases haff with ⟨c, rfl⟩ | ⟨v, rfl⟩ <;> simp
      rw [MvPolynomial.homogeneousComponent_eq_zero 2 q (by omega)]
      exact Submodule.zero_mem _
    · have hi5 : (i : ℕ) < 5 := lt_of_lt_of_le i.isLt hm
      refine Submodule.subset_span ⟨⟨i, hi5⟩, ?_⟩
      dsimp only [ℓ, r_m]; split_ifs with h <;> [exact (hℓmg i).2.2.symm; exact absurd i.isLt h]

private lemma orbit3a_subcase_m_le_4 {F : Type*} [Field F]
    {m : ℕ} (hm4 : m ≤ 4) (S : CircuitSeq F (Fin 7) m)
    (hcomp : S.computes (List.ofFn (orbit3aCoordFun F)))
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x})) :
    False := by
  classical
  by_cases hdeg2 : ∀ i : Fin m, (S.q i).totalDegree ≤ 2
  · exact orbit3a_subcase_deg_le_two (by omega) S hcomp hnonred hdeg2
  · push Not at hdeg2
    obtain ⟨i₀, hi₀⟩ := hdeg2
    let D : ℕ := Finset.univ.sup fun i : Fin m => (S.q i).totalDegree
    obtain ⟨i_top, _, hi_top⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m))
      ⟨i₀, Finset.mem_univ i₀⟩ fun i => (S.q i).totalDegree
    have hD_eq : (S.q i_top).totalDegree = D := hi_top.symm
    have hD3 : 3 ≤ D := by
      have := Finset.le_sup (f := fun i : Fin m => (S.q i).totalDegree) (Finset.mem_univ i₀)
      omega
    obtain ⟨hq_ne, _⟩ := orbit3a_coord_gate_nonred_bounds S hnonred
    obtain ⟨aff, v, haff_deg, hv_eq, hv_li⟩ := orbit3a_coord_linearIndependent_v S hcomp
    let Q_D : Fin m → MvPolynomial (Fin 7) F := fun i => MvPolynomial.homogeneousComponent D (S.q i)
    have hQ_zero : ∀ j : Fin 4, ∑ i : Fin m, v j i • Q_D i = 0 := fun j => by
      have h0T := MvPolynomial.homogeneousComponent_eq_zero D (orbit3aCoordFun F j)
        (lt_of_le_of_lt (orbit3aCoordFun_isHomogeneous_two F j).totalDegree_le (by omega))
      have h0aff := MvPolynomial.homogeneousComponent_eq_zero D (aff j)
        (lt_of_le_of_lt (haff_deg j) (by omega))
      have hcongr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) D) (hv_eq j)
      rw [h0T, map_add, h0aff, zero_add, map_sum] at hcongr
      simp_rw [map_smul] at hcongr
      exact hcongr.symm
    have htop : Submodule.span F (Set.range v) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank F (Submodule.span F (Set.range v)) ≤ m := by
        simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (Submodule.span F (Set.range v))
      rw [finrank_span_eq_card hv_li, Fintype.card_fin] at hle ⊢
      have hm_eq : m = 4 := by omega
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hm_eq]
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (htop ▸ Submodule.mem_top : Pi.single i_top (1 : F) ∈ _)
    have hsum : Pi.single i_top (1 : F) = ∑ j : Fin 4, f j • v j := by
      rw [← hf, Finsupp.sum_fintype]; intro; simp
    have hQD_zero : Q_D i_top = 0 := by
      calc Q_D i_top = ∑ i : Fin m, ((Pi.single i_top (1 : F) : Fin m → F) i) • Q_D i := by
            rw [Finset.sum_eq_single i_top (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
              (fun h => absurd (Finset.mem_univ i_top) h)]; simp
        _ = ∑ i : Fin m, (∑ j : Fin 4, f j • v j) i • Q_D i :=
            Finset.sum_congr rfl fun i _ => by rw [congrFun hsum i]
        _ = ∑ j : Fin 4, f j • ∑ i : Fin m, v j i • Q_D i := by
            simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hQ_zero j, smul_zero]
    have hQD_ne : Q_D i_top ≠ 0 := by
      dsimp only [Q_D]; rw [← hD_eq]; exact homogeneousComponent_top_ne_zero (hq_ne i_top).1
    exact hQD_ne hQD_zero

private lemma qpart_fin5_repr {F : Type*} [Field F] {m : ℕ}
    (S : CircuitSeq F (Fin 7) m) (k : Fin m) {qp : MvPolynomial (Fin 7) F}
    (hqp : qp ∈ Submodule.span F {x | ∃ j < k, S.q j = x}) :
    ∃ b : Fin m → F, (∀ j : Fin m, ¬ j < k → b j = 0) ∧ qp = ∑ j : Fin m, b j • S.q j := by
  induction hqp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i hi => by simp [Pi.single_eq_of_ne (show i ≠ j by rintro rfl; exact hi hj)], ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨bx, hbx, rfl⟩ := hx; obtain ⟨by', hby, rfl⟩ := hy
    refine ⟨bx + by', fun i hi => by simp [hbx i hi, hby i hi], ?_⟩
    rw [← Finset.sum_add_distrib]; simp only [Pi.add_apply, add_smul]
  | smul c x _ hx =>
    obtain ⟨bx, hbx, rfl⟩ := hx
    refine ⟨c • bx, fun i hi => by simp [hbx i hi], ?_⟩
    rw [Finset.smul_sum]; simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

private lemma xy_not_dvd_contradiction {F : Type*} [Field F]
    (S : CircuitSeq F (Fin 7) 5) (D : ℕ) (hD3 : 3 ≤ D)
    (hq_ne : ∀ i : Fin 5, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree)
    (hu_ne : ∀ i : Fin 5, ∀ u ∈ S.factors i, u ≠ 0)
    (r : Fin 5 → F) (i_top : Fin 5) (hr_top : r i_top = 1)
    (P : Fin 5 → MvPolynomial (Fin 7) F)
    (hP_def : ∀ k, r k ≠ 0 → P k = (r k)⁻¹ • S.q k)
    (hq_degD : ∀ k, r k ≠ 0 → (S.q k).totalDegree = D)
    (hPk_top : ∀ k, r k ≠ 0 → MvPolynomial.homogeneousComponent D (P k) =
      MvPolynomial.homogeneousComponent D (S.q i_top))
    (hP_diff : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (P k₁ - P k₂).totalDegree ≤ 2)
    (hT2_mem : ∃ α₂ : F, orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧
        x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) })
    (M₀ : List (MvPolynomial (Fin 7) F))
    (hM₀_mem : ∀ ℓ ∈ M₀, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0)
    {c_top : F} (hc_top : c_top ≠ 0)
    (hQD_eq : ∀ k, r k ≠ 0 → MvPolynomial.homogeneousComponent D (S.q k) =
      MvPolynomial.C (r k * c_top) * M₀.prod)
    (hfac_deg1 : ∀ k, r k ≠ 0 → ∀ u ∈ S.factors k, u.totalDegree ≤ 1) : False := by
  classical
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  let S₀ := Submodule.span F { ℓ : MvPolynomial (Fin 7) F | ℓ ∈ M₀ }
  have hS₀_hom : ∀ m ∈ S₀, m.IsHomogeneous 1 := fun m hm =>
    isHomogeneous_mem_span_of_forall (fun ℓ hℓ => (hM₀_mem ℓ hℓ).1) hm
  have hM₀_prime : ∀ ℓ ∈ M₀, Prime ℓ := fun ℓ hℓ =>
    mvPolynomial_prime_of_totalDegree_one ((hM₀_mem ℓ hℓ).1.totalDegree (hM₀_mem ℓ hℓ).2)
  have hfac_in_S₀ : ∀ k, r k ≠ 0 → ∀ u ∈ S.factors k, MvPolynomial.homogeneousComponent 1 u ∈ S₀ := by
    intro k hrk u hu
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hfac_deg1 k hrk u hu) with h0 | h1
    · rw [MvPolynomial.homogeneousComponent_eq_zero 1 u (by omega)]; exact S₀.zero_mem
    · have hperm := List.perm_cons_erase hu
      have hqk_mul : S.q k = u * ((S.factors k).erase u).prod := by
        rw [S.q_eq k, hperm.prod_eq, List.prod_cons]
      let w := ((S.factors k).erase u).prod
      have hw_ne : w ≠ 0 := fun hw0 => (hq_ne k).1 (by dsimp [w] at hw0; rw [hqk_mul, hw0, mul_zero])
      have hw_deg : u.totalDegree + w.totalDegree = D := by
        rw [← totalDegree_mul_eq (hu_ne k u hu) hw_ne, ← hqk_mul, hq_degD k hrk]
      have htop_k := homogeneousComponent_top_mul u w
      rw [← hqk_mul, hw_deg, h1] at htop_k
      have hu1_ne : MvPolynomial.homogeneousComponent 1 u ≠ 0 := by
        have := homogeneousComponent_top_ne_zero (hu_ne k u hu); rwa [h1] at this
      have hu1_prime : Prime (MvPolynomial.homogeneousComponent 1 u) :=
        mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.homogeneousComponent_isHomogeneous 1 u).totalDegree hu1_ne)
      have hu1_dvd : MvPolynomial.homogeneousComponent 1 u ∣ M₀.prod := by
        have hcinv : (MvPolynomial.C (r k * c_top)⁻¹ : MvPolynomial (Fin 7) F) * MvPolynomial.C (r k * c_top) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero hrk hc_top), map_one]
        refine ⟨MvPolynomial.C (r k * c_top)⁻¹ * MvPolynomial.homogeneousComponent w.totalDegree w, ?_⟩
        calc M₀.prod = 1 * M₀.prod := (one_mul _).symm
          _ = MvPolynomial.C (r k * c_top)⁻¹ * (MvPolynomial.C (r k * c_top) * M₀.prod) := by rw [← hcinv, mul_assoc]
          _ = MvPolynomial.homogeneousComponent 1 u * (MvPolynomial.C (r k * c_top)⁻¹ *
                MvPolynomial.homogeneousComponent w.totalDegree w) := by
              rw [← hQD_eq k hrk, htop_k, mul_left_comm]
      obtain ⟨ℓ, hℓM₀, q', hq'⟩ := prime_dvd_list_prod hu1_prime hu1_dvd
      rcases (hM₀_prime ℓ hℓM₀).irreducible.isUnit_or_isUnit hq' with huu | hqu
      · exact absurd huu hu1_prime.not_isUnit
      · obtain ⟨c', _, hc'⟩ := isUnit_mvPolynomial_eq_C hqu
        have hc'0 : c' ≠ 0 := fun hc0 => by
          rw [hc', hc0, map_zero, mul_zero] at hq'; exact (hM₀_mem ℓ hℓM₀).2 hq'
        have h_eq : MvPolynomial.homogeneousComponent 1 u = c'⁻¹ • ℓ := by
          rw [hq', hc', Algebra.smul_def, MvPolynomial.algebraMap_eq]
          calc MvPolynomial.homogeneousComponent 1 u = (MvPolynomial.homogeneousComponent 1 u * MvPolynomial.C c') *
                MvPolynomial.C c'⁻¹ := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc'0, map_one, mul_one]
            _ = MvPolynomial.C c'⁻¹ * (MvPolynomial.homogeneousComponent 1 u * MvPolynomial.C c') := mul_comm _ _
        rw [h_eq]; exact S₀.smul_mem _ (Submodule.subset_span hℓM₀)
  obtain ⟨α₂, hT2⟩ := hT2_mem
  by_cases hdim4 : 4 ≤ Module.finrank F S₀
  · have hP_all_eq : ∀ k, r k ≠ 0 → P k = P i_top := fun k hrk => by
      have hfilt : ∀ j, r j ≠ 0 → ∃ c : F, c ≠ 0 ∧
          (∀ u ∈ (S.factors j).filter (fun u => decide (u.totalDegree = 1)), u.totalDegree = 1) ∧
          P j = MvPolynomial.C ((r j)⁻¹ * c) * ((S.factors j).filter (fun u => decide (u.totalDegree = 1))).prod := by
        intro j hrj
        obtain ⟨c, hc0, hprod, _⟩ := list_affine_filter_deg_one (S.factors j) (hu_ne j) (hfac_deg1 j hrj)
        refine ⟨c, hc0, fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2, ?_⟩
        rw [hP_def j hrj, S.q_eq j, hprod, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
      obtain ⟨c₀', hc₀', hL₀1, hP₀_eq⟩ := hfilt i_top hr_itop_ne
      obtain ⟨ck', hck', hLk1, hPk_eq⟩ := hfilt k hrk
      let L₀ := (S.factors i_top).filter (fun u => decide (u.totalDegree = 1))
      have hc₀_inv_ne : (r i_top)⁻¹ * c₀' ≠ 0 := mul_ne_zero (inv_ne_zero hr_itop_ne) hc₀'
      have hL₀_len : L₀.length = D := by
        obtain ⟨hPdeg, _⟩ := affine_list_top hc₀_inv_ne hL₀1
        change (MvPolynomial.C ((r i_top)⁻¹ * c₀') * L₀.prod).totalDegree = L₀.length at hPdeg
        rw [← hP₀_eq, hP_def i_top hr_itop_ne, hr_top, inv_one, one_smul, hq_degD i_top hr_itop_ne] at hPdeg
        exact hPdeg.symm
      have hdim_L₀ : 4 ≤ Module.finrank F (Submodule.span F { ℓ | ℓ ∈ L₀.map (MvPolynomial.homogeneousComponent 1) }) := by
        have hle : S₀ ≤ Submodule.span F { ℓ | ℓ ∈ L₀.map (MvPolynomial.homogeneousComponent 1) } := by
          rw [Submodule.span_le]
          intro ℓ hℓ
          have hℓ_prime : Prime ℓ := hM₀_prime ℓ hℓ
          have hℓ_dvd : ℓ ∣ (L₀.map (MvPolynomial.homogeneousComponent 1)).prod := by
            obtain ⟨_, hP0_top⟩ := affine_list_top hc₀_inv_ne hL₀1
            change MvPolynomial.homogeneousComponent L₀.length (MvPolynomial.C ((r i_top)⁻¹ * c₀') * L₀.prod) =
              MvPolynomial.C ((r i_top)⁻¹ * c₀') * (L₀.map (MvPolynomial.homogeneousComponent 1)).prod at hP0_top
            rw [← hP₀_eq, hL₀_len, hPk_top i_top hr_itop_ne, hQD_eq i_top hr_itop_ne] at hP0_top
            have hdvd_M0 : ℓ ∣ MvPolynomial.C (r i_top * c_top) * M₀.prod := dvd_mul_of_dvd_right (List.dvd_prod hℓ) _
            rw [hP0_top] at hdvd_M0
            rcases hℓ_prime.dvd_or_dvd hdvd_M0 with hC | hL
            · have hcu : IsUnit (MvPolynomial.C ((r i_top)⁻¹ * c₀') : MvPolynomial (Fin 7) F) :=
                ⟨⟨MvPolynomial.C _, MvPolynomial.C _⁻¹,
                  by rw [← map_mul, mul_inv_cancel₀ hc₀_inv_ne, map_one],
                  by rw [← map_mul, inv_mul_cancel₀ hc₀_inv_ne, map_one]⟩, rfl⟩
              exact absurd (isUnit_of_dvd_unit hC hcu) hℓ_prime.not_isUnit
            · exact hL
          obtain ⟨ℓ', hℓ'mem, q', hq'⟩ := prime_dvd_list_prod hℓ_prime hℓ_dvd
          obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hℓ'mem
          have hu'1 : u'.totalDegree = 1 := hL₀1 u' hu'
          have hu'ne : u' ≠ 0 := fun h0 => by simp [h0] at hu'1
          have hhom1_ne : MvPolynomial.homogeneousComponent 1 u' ≠ 0 := by
            have := homogeneousComponent_top_ne_zero hu'ne; rwa [hu'1] at this
          have hprime' : Prime (MvPolynomial.homogeneousComponent 1 u') :=
            mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.homogeneousComponent_isHomogeneous 1 u').totalDegree hhom1_ne)
          rcases hprime'.irreducible.isUnit_or_isUnit hq' with hℓu | hqu
          · exact absurd hℓu hℓ_prime.not_isUnit
          · obtain ⟨c', _, hc'⟩ := isUnit_mvPolynomial_eq_C hqu
            have hc'0 : c' ≠ 0 := fun hc0 => by rw [hc', hc0, map_zero, mul_zero] at hq'; exact hhom1_ne hq'
            have h_eq : ℓ = c'⁻¹ • MvPolynomial.homogeneousComponent 1 u' := by
              rw [hq', hc', Algebra.smul_def, MvPolynomial.algebraMap_eq]
              calc ℓ = (ℓ * MvPolynomial.C c') * MvPolynomial.C c'⁻¹ := by
                    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc'0, map_one, mul_one]
                _ = MvPolynomial.C c'⁻¹ * (ℓ * MvPolynomial.C c') := mul_comm _ _
            rw [h_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span hℓ'mem)
        have : Module.Finite F S₀ := Module.Finite.span_of_finite F M₀.finite_toSet
        have : Module.Finite F (Submodule.span F { ℓ | ℓ ∈ L₀.map (MvPolynomial.homogeneousComponent 1) }) :=
          Module.Finite.span_of_finite F (L₀.map _).finite_toSet
        exact hdim4.trans (Submodule.finrank_mono hle)
      exact affine_prod_eq_of_diff_le_two hc₀_inv_ne
        (mul_ne_zero (inv_ne_zero hrk) hck') hL₀1 hLk1 hP₀_eq hPk_eq (by rw [hL₀_len]; exact hD3)
        (by rw [hL₀_len, hPk_top k hrk, hPk_top i_top hr_itop_ne]) (hP_diff k i_top hrk hr_itop_ne)
        hdim_L₀
    have hbot : Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧
        x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) } = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, hrk, rfl⟩
      rw [hP_all_eq k hrk, sub_self, map_zero]
    rw [hbot, Submodule.mem_bot] at hT2
    exact orbit3a_T2_not_in_xy_plus_span3 (fun _ => 0) (fun _ => MvPolynomial.isHomogeneous_zero _ _ _) α₂
      (by rw [hT2]; exact Submodule.zero_mem _)
  · have hdim3 : Module.finrank F S₀ ≤ 3 := by omega
    have : Module.Finite F S₀ := Module.Finite.span_of_finite F M₀.finite_toSet
    obtain ⟨b, hb_hom, hS₀_le⟩ := span_three_of_finrank_le_three S₀ hS₀_hom hdim3
    refine orbit3a_T2_not_in_xy_plus_span3 b hb_hom α₂ (Submodule.span_le.mpr ?_ hT2)
    rintro _ ⟨k, hrk, rfl⟩
    rw [map_sub, hP_def k hrk, hP_def i_top hr_itop_ne, map_smul, map_smul, S.q_eq k, S.q_eq i_top]
    have hk_mem := (list_prod_affine_homogeneousComponent_two S₀ (S.factors k)
      (hfac_deg1 k hrk) (hfac_in_S₀ k hrk)).2.2
    have hi_mem := (list_prod_affine_homogeneousComponent_two S₀ (S.factors i_top)
      (hfac_deg1 i_top hr_itop_ne) (hfac_in_S₀ i_top hr_itop_ne)).2.2
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · refine Submodule.span_mono ?_ hk_mem
      rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact Or.inr ⟨m₁, hS₀_le hm₁, m₂, hS₀_le hm₂, rfl⟩
    · refine Submodule.span_mono ?_ hi_mem
      rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact Or.inr ⟨m₁, hS₀_le hm₁, m₂, hS₀_le hm₂, rfl⟩

end Orbit3aSetup

/-! ## Section 4: Algebraic Core Lemmas for `xy ∣ Π` (`D = 3, 4` and `D ≥ 5`) -/

section Orbit3aCaseCore

private lemma isHomogeneous_smul {R σ : Type*} [CommRing R] {n : ℕ} (a : R)
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) : (a • p).IsHomogeneous n := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← zero_add n]
  exact (MvPolynomial.isHomogeneous_C σ a).mul hp

private lemma orbit3a_T2_not_xy_plus_mul_line {F : Type*} [Field F]
    {S_gen : Set (MvPolynomial (Fin 7) F)} (l₀ : MvPolynomial (Fin 7) F) (hl₀ : l₀.IsHomogeneous 1)
    (hgen : ∀ q ∈ S_gen, ∃ (c : F) (M : MvPolynomial (Fin 7) F),
      M.IsHomogeneous 1 ∧ q = c • (MvPolynomial.X 0 * MvPolynomial.X 1) + M * l₀)
    (α₂ : F) (hT2 : orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈ Submodule.span F S_gen) :
    False := by
  have hrep : ∀ q ∈ Submodule.span F S_gen, ∃ (c : F) (M : MvPolynomial (Fin 7) F),
      M.IsHomogeneous 1 ∧ q = c • (MvPolynomial.X 0 * MvPolynomial.X 1) + M * l₀ := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => exact ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨cx, Mx, hMx, rfl⟩ := hx; obtain ⟨cy, My, hMy, rfl⟩ := hy
      exact ⟨cx + cy, Mx + My, hMx.add hMy, by rw [add_smul, add_mul]; ring⟩
    | smul a x _ hx =>
      obtain ⟨cx, Mx, hMx, rfl⟩ := hx
      exact ⟨a * cx, a • Mx, isHomogeneous_smul a hMx, by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring⟩
  obtain ⟨β, M, hM, hEq⟩ := hrep _ hT2
  refine orbit3a_T2_not_in_xy_plus_span3 ![M, l₀, 0] (fun a => by fin_cases a <;> simp [hM, hl₀, MvPolynomial.isHomogeneous_zero]) (α₂ + β) ?_
  have hsub : orbit3aCoordFun F 2 - (α₂ + β) • (MvPolynomial.X 0 * MvPolynomial.X 1) = M * l₀ := by
    calc orbit3aCoordFun F 2 - (α₂ + β) • (MvPolynomial.X 0 * MvPolynomial.X 1)
        = (orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1)) - β • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
            rw [add_smul]; abel
      _ = M * l₀ := by rw [hEq]; abel
  rw [hsub]
  exact Submodule.subset_span (Or.inr ⟨M, Submodule.subset_span ⟨0, by simp⟩,
    l₀, Submodule.subset_span ⟨1, by simp⟩, rfl⟩)

private lemma orbit3a_T2_not_xy_plus_pair {F : Type*} [Field F]
    {S_gen : Set (MvPolynomial (Fin 7) F)} (l₁ l₂ : MvPolynomial (Fin 7) F)
    (h₁ : l₁.IsHomogeneous 1) (h₂ : l₂.IsHomogeneous 1)
    (hgen : ∀ q ∈ S_gen, q ∈ Submodule.span F ({MvPolynomial.X 0 * MvPolynomial.X 1, l₁ * l₂} : Set _))
    (α₂ : F) (hT2 : orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈ Submodule.span F S_gen) :
    False := by
  have hmem := (Submodule.span_le.mpr hgen) hT2
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨c₁, c₂, hEq⟩ := hmem
  refine orbit3a_T2_not_in_xy_plus_span3 ![l₁, l₂, 0]
    (fun a => by fin_cases a <;> simp [h₁, h₂, MvPolynomial.isHomogeneous_zero]) (α₂ + c₁) ?_
  have hsub : orbit3aCoordFun F 2 - (α₂ + c₁) • (MvPolynomial.X 0 * MvPolynomial.X 1) = (c₂ • l₁) * l₂ := by
    calc orbit3aCoordFun F 2 - (α₂ + c₁) • (MvPolynomial.X 0 * MvPolynomial.X 1)
        = (orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1)) - c₁ • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
            rw [add_smul]; abel
      _ = c₂ • (l₁ * l₂) := by rw [← hEq]; abel
      _ = (c₂ • l₁) * l₂ := by rw [smul_mul_assoc]
  rw [hsub]
  exact Submodule.subset_span (Or.inr ⟨c₂ • l₁, Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩),
    l₂, Submodule.subset_span ⟨1, by simp⟩, rfl⟩)

private lemma not_dvd_X0_or_X1 {F : Type*} [Field F] {l₀ : MvPolynomial (Fin 7) F}
    (hl₁ : l₀.IsHomogeneous 1) (hl₀ : l₀ ≠ 0)
    (hn0 : ¬ Associated l₀ (MvPolynomial.X 0)) (hn1 : ¬ Associated l₀ (MvPolynomial.X 1)) :
    ¬ l₀ ∣ (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  have hlp : Prime l₀ := mvPolynomial_prime_of_totalDegree_one (hl₁.totalDegree hl₀)
  have hx0p : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) :=
    mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.isHomogeneous_X F 0).totalDegree (MvPolynomial.X_ne_zero 0))
  have hx1p : Prime (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) :=
    mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.isHomogeneous_X F 1).totalDegree (MvPolynomial.X_ne_zero 1))
  intro hdvd
  rcases hlp.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · rcases hx0p.irreducible.isUnit_or_isUnit hq with hlu | hqu
    · exact hlp.not_isUnit hlu
    · obtain ⟨uc, huc⟩ := hqu; exact hn0 ⟨uc, by rw [hq, huc]⟩
  · rcases hx1p.irreducible.isUnit_or_isUnit hq with hlu | hqu
    · exact hlp.not_isUnit hlu
    · obtain ⟨uc, huc⟩ := hqu; exact hn1 ⟨uc, by rw [hq, huc]⟩

private lemma prime_dvd_C_eq_zero {F V : Type*} [Field F] {l₀ : MvPolynomial V F}
    (hl₁ : l₀.IsHomogeneous 1) (hl₀ : l₀ ≠ 0) {c : F}
    (hdvd : l₀ ∣ MvPolynomial.C c) : c = 0 := by
  by_contra hc
  have hcu : IsUnit (MvPolynomial.C c : MvPolynomial V F) :=
    ⟨⟨MvPolynomial.C c, MvPolynomial.C c⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hc, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hc, map_one]⟩, rfl⟩
  exact (mvPolynomial_prime_of_totalDegree_one (hl₁.totalDegree hl₀)).not_isUnit (isUnit_of_dvd_unit hdvd hcu)

private lemma d4_m_other_2_diff {F : Type*} [Field F]
    {L_k L₀ l₁ l₂ : MvPolynomial (Fin 7) F}
    (hLk : L_k.IsHomogeneous 1) (hL₀ : L₀.IsHomogeneous 1)
    (hl₁ : l₁.IsHomogeneous 1) (hl₁0 : l₁ ≠ 0) (hn₁0 : ¬ Associated l₁ (MvPolynomial.X 0)) (hn₁1 : ¬ Associated l₁ (MvPolynomial.X 1))
    (hl₂ : l₂.IsHomogeneous 1) (hl₂0 : l₂ ≠ 0) (hn₂0 : ¬ Associated l₂ (MvPolynomial.X 0)) (hn₂1 : ¬ Associated l₂ (MvPolynomial.X 1))
    {d_k d₀ a_k a₀ b_k b₀ : F}
    (hdiff : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k + MvPolynomial.C d_k) * (l₁ + MvPolynomial.C a_k) * (l₂ + MvPolynomial.C b_k) -
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀ + MvPolynomial.C d₀) * (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b₀)).totalDegree ≤ 2) :
    MvPolynomial.homogeneousComponent 2
      ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k + MvPolynomial.C d_k) * (l₁ + MvPolynomial.C a_k) * (l₂ + MvPolynomial.C b_k) -
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀ + MvPolynomial.C d₀) * (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b₀)) ∈
      Submodule.span F ({MvPolynomial.X 0 * MvPolynomial.X 1, l₁ * l₂} : Set _) := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have hexp : ∀ (L : MvPolynomial (Fin 7) F) (d a b : F), L.IsHomogeneous 1 →
      MvPolynomial.homogeneousComponent 3 ((xy + L + MvPolynomial.C d) * (l₁ + MvPolynomial.C a) * (l₂ + MvPolynomial.C b)) =
        xy * (a • l₂ + b • l₁) + L * l₁ * l₂ ∧
      MvPolynomial.homogeneousComponent 2 ((xy + L + MvPolynomial.C d) * (l₁ + MvPolynomial.C a) * (l₂ + MvPolynomial.C b)) =
        (a * b) • xy + L * (a • l₂ + b • l₁) + d • (l₁ * l₂) := by
    intro L d a b hL
    have hsplit : (xy + L + MvPolynomial.C d) * (l₁ + MvPolynomial.C a) * (l₂ + MvPolynomial.C b) =
        xy * l₁ * l₂ + (xy * (a • l₂ + b • l₁) + L * l₁ * l₂) +
        ((a * b) • xy + L * (a • l₂ + b • l₁) + d • (l₁ * l₂)) +
        (d • (a • l₂ + b • l₁) + (a * b) • L) + MvPolynomial.C (d * a * b) := by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
    have h4 : (xy * l₁ * l₂).IsHomogeneous 4 := (hxy.mul hl₁).mul hl₂
    have h3 : (xy * (a • l₂ + b • l₁) + L * l₁ * l₂).IsHomogeneous 3 :=
      (hxy.mul ((isHomogeneous_smul a hl₂).add (isHomogeneous_smul b hl₁))).add ((hL.mul hl₁).mul hl₂)
    have h2 : ((a * b) • xy + L * (a • l₂ + b • l₁) + d • (l₁ * l₂)).IsHomogeneous 2 :=
      ((isHomogeneous_smul (a * b) hxy).add (hL.mul ((isHomogeneous_smul a hl₂).add (isHomogeneous_smul b hl₁)))).add
        (isHomogeneous_smul d (hl₁.mul hl₂))
    have h1 : (d • (a • l₂ + b • l₁) + (a * b) • L).IsHomogeneous 1 :=
      (isHomogeneous_smul d ((isHomogeneous_smul a hl₂).add (isHomogeneous_smul b hl₁))).add (isHomogeneous_smul (a * b) hL)
    have h0 : (MvPolynomial.C (d * a * b) : MvPolynomial (Fin 7) F).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
    have hm : ∀ (m : ℕ) {n : ℕ} {q : MvPolynomial (Fin 7) F}, q.IsHomogeneous n → m ≠ n →
        MvPolynomial.homogeneousComponent m q = 0 := fun m _ _ hq hmn =>
      (MvPolynomial.homogeneousComponent_of_mem hq).trans (ite_eq_right hmn)
    rw [hsplit]
    constructor
    · simp only [map_add, MvPolynomial.homogeneousComponent_eq_self h3, hm 3 h4 (by decide),
        hm 3 h2 (by decide), hm 3 h1 (by decide), hm 3 h0 (by decide)]; abel
    · simp only [map_add, MvPolynomial.homogeneousComponent_eq_self h2, hm 2 h4 (by decide),
        hm 2 h3 (by decide), hm 2 h1 (by decide), hm 2 h0 (by decide)]; abel
  have h3_zero : MvPolynomial.homogeneousComponent 3
      ((xy + L_k + MvPolynomial.C d_k) * (l₁ + MvPolynomial.C a_k) * (l₂ + MvPolynomial.C b_k) -
       (xy + L₀ + MvPolynomial.C d₀) * (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b₀)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 3 _ (lt_of_le_of_lt hdiff (by decide))
  rw [map_sub, (hexp L_k d_k a_k b_k hLk).1, (hexp L₀ d₀ a₀ b₀ hL₀).1] at h3_zero
  rw [map_sub, (hexp L_k d_k a_k b_k hLk).2, (hexp L₀ d₀ a₀ b₀ hL₀).2]
  have hl₁p : Prime l₁ := mvPolynomial_prime_of_totalDegree_one (hl₁.totalDegree hl₁0)
  have hl₂p : Prime l₂ := mvPolynomial_prime_of_totalDegree_one (hl₂.totalDegree hl₂0)
  by_cases hass : Associated l₁ l₂
  · obtain ⟨γ, hγ0, hγ⟩ := associated_of_isHomogeneous_one_iff.mp hass
    have hEq3 : xy * (MvPolynomial.C ((a_k * γ + b_k) - (a₀ * γ + b₀))) + (L_k - L₀) * (γ • l₁) = 0 := by
      apply mul_right_cancel₀ hl₁0; rw [zero_mul]
      calc (xy * MvPolynomial.C ((a_k * γ + b_k) - (a₀ * γ + b₀)) + (L_k - L₀) * (γ • l₁)) * l₁
          = (xy * (a_k • l₂ + b_k • l₁) + L_k * l₁ * l₂) -
            (xy * (a₀ • l₂ + b₀ • l₁) + L₀ * l₁ * l₂) := by
              rw [hγ]; simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_add, map_mul]; ring
        _ = 0 := h3_zero
    have hdvd1 : l₁ ∣ xy * MvPolynomial.C ((a_k * γ + b_k) - (a₀ * γ + b₀)) :=
      ⟨-(L_k - L₀) * MvPolynomial.C γ, by
        have := hEq3; rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] at this; linear_combination this⟩
    have hc0 : (a_k * γ + b_k) - (a₀ * γ + b₀) = 0 := by
      rcases hl₁p.dvd_or_dvd hdvd1 with hxy_d | hC_d
      · exact absurd hxy_d (not_dvd_X0_or_X1 hl₁ hl₁0 hn₁0 hn₁1)
      · exact prime_dvd_C_eq_zero hl₁ hl₁0 hC_d
    have hL_eq : L_k = L₀ := by
      rw [hc0, map_zero, mul_zero, zero_add] at hEq3
      exact sub_eq_zero.mp ((mul_eq_zero.mp hEq3).resolve_right (smul_ne_zero hγ0 hl₁0))
    have hlin_eq : a_k • l₂ + b_k • l₁ = a₀ • l₂ + b₀ • l₁ := by
      rw [hγ]; simp only [smul_smul, ← add_smul]
      exact congrArg (· • l₁) (sub_eq_zero.mp hc0)
    have hdiff2 : ((a_k * b_k) • xy + L_k * (a_k • l₂ + b_k • l₁) + d_k • (l₁ * l₂)) -
        ((a₀ * b₀) • xy + L₀ * (a₀ • l₂ + b₀ • l₁) + d₀ • (l₁ * l₂)) =
        (a_k * b_k - a₀ * b₀) • xy + (d_k - d₀) • (l₁ * l₂) := by
      rw [hL_eq, hlin_eq, sub_smul, sub_smul]; abel
    rw [hdiff2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · have hdvd1 : l₁ ∣ xy * ((a_k - a₀) • l₂ + (b_k - b₀) • l₁) :=
      ⟨-(L_k - L₀) * l₂, by
        have h' : xy * ((a_k - a₀) • l₂ + (b_k - b₀) • l₁) + (L_k - L₀) * l₁ * l₂ = 0 := by
          calc xy * ((a_k - a₀) • l₂ + (b_k - b₀) • l₁) + (L_k - L₀) * l₁ * l₂
              = (xy * (a_k • l₂ + b_k • l₁) + L_k * l₁ * l₂) -
                (xy * (a₀ • l₂ + b₀ • l₁) + L₀ * l₁ * l₂) := by simp only [sub_smul]; ring
            _ = 0 := h3_zero
        linear_combination h'⟩
    have ha_eq : a_k = a₀ := by
      rcases hl₁p.dvd_or_dvd hdvd1 with hxy_d | hrest
      · exact absurd hxy_d (not_dvd_X0_or_X1 hl₁ hl₁0 hn₁0 hn₁1)
      · have hdvd2 : l₁ ∣ MvPolynomial.C (a_k - a₀) * l₂ := by
          obtain ⟨q, hq⟩ := hrest
          refine ⟨q - MvPolynomial.C (b_k - b₀), ?_⟩
          rw [mul_sub, ← hq, Algebra.smul_def, MvPolynomial.algebraMap_eq,
            Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
        rcases hl₁p.dvd_or_dvd hdvd2 with hC | h2_d
        · exact sub_eq_zero.mp (prime_dvd_C_eq_zero hl₁ hl₁0 hC)
        · exfalso; obtain ⟨q, hq⟩ := h2_d
          rcases hl₂p.irreducible.isUnit_or_isUnit hq with h1u | hqu
          · exact hl₁p.not_isUnit h1u
          · obtain ⟨uc, huc⟩ := hqu; exact hass ⟨uc, by rw [hq, huc]⟩
    have hEq3' : xy * ((b_k - b₀) • l₁) + (L_k - L₀) * l₁ * l₂ = 0 := by
      rw [ha_eq] at h3_zero
      calc xy * ((b_k - b₀) • l₁) + (L_k - L₀) * l₁ * l₂
          = (xy * (a₀ • l₂ + b_k • l₁) + L_k * l₁ * l₂) -
            (xy * (a₀ • l₂ + b₀ • l₁) + L₀ * l₁ * l₂) := by simp only [sub_smul]; ring
        _ = 0 := h3_zero
    have hEq3'' : xy * MvPolynomial.C (b_k - b₀) + (L_k - L₀) * l₂ = 0 := by
      apply mul_right_cancel₀ hl₁0; rw [zero_mul]
      calc (xy * MvPolynomial.C (b_k - b₀) + (L_k - L₀) * l₂) * l₁
          = xy * ((b_k - b₀) • l₁) + (L_k - L₀) * l₁ * l₂ := by
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
        _ = 0 := hEq3'
    have hb_eq : b_k = b₀ := by
      have hdvd2 : l₂ ∣ xy * MvPolynomial.C (b_k - b₀) := ⟨-(L_k - L₀), by linear_combination hEq3''⟩
      rcases hl₂p.dvd_or_dvd hdvd2 with hxy_d | hC_d
      · exact absurd hxy_d (not_dvd_X0_or_X1 hl₂ hl₂0 hn₂0 hn₂1)
      · exact sub_eq_zero.mp (prime_dvd_C_eq_zero hl₂ hl₂0 hC_d)
    have hL_eq : L_k = L₀ := by
      rw [hb_eq, sub_self, map_zero, mul_zero, zero_add] at hEq3''
      exact sub_eq_zero.mp ((mul_eq_zero.mp hEq3'').resolve_right hl₂0)
    have hdiff2 : ((a_k * b_k) • xy + L_k * (a_k • l₂ + b_k • l₁) + d_k • (l₁ * l₂)) -
        ((a₀ * b₀) • xy + L₀ * (a₀ • l₂ + b₀ • l₁) + d₀ • (l₁ * l₂)) = (d_k - d₀) • (l₁ * l₂) := by
      rw [ha_eq, hb_eq, hL_eq, sub_smul]; abel
    rw [hdiff2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

private lemma d4_m_other_1_diff {F : Type*} [Field F]
    {L_k L₀ u_ex v_ex l₀ : MvPolynomial (Fin 7) F}
    (hLk : L_k.IsHomogeneous 1) (hL₀ : L₀.IsHomogeneous 1)
    (hu_ex : u_ex.IsHomogeneous 1) (hu_ne : u_ex ≠ 0) (huv : u_ex * v_ex = MvPolynomial.X 0 * MvPolynomial.X 1)
    (hv_ex : v_ex.IsHomogeneous 1)
    (hl : l₀.IsHomogeneous 1) (hl0 : l₀ ≠ 0) (hn0 : ¬ Associated l₀ (MvPolynomial.X 0))
    (hn1 : ¬ Associated l₀ (MvPolynomial.X 1)) (hnu : ¬ Associated l₀ u_ex)
    {d_k d₀ α_k α₀ c_k c₀ : F}
    (hdiff : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k + MvPolynomial.C d_k) * (u_ex + MvPolynomial.C α_k) * (l₀ + MvPolynomial.C c_k) -
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀ + MvPolynomial.C d₀) * (u_ex + MvPolynomial.C α₀) * (l₀ + MvPolynomial.C c₀)).totalDegree ≤ 2) :
    ∃ M : MvPolynomial (Fin 7) F, M.IsHomogeneous 1 ∧
      MvPolynomial.homogeneousComponent 2
        ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k + MvPolynomial.C d_k) * (u_ex + MvPolynomial.C α_k) * (l₀ + MvPolynomial.C c_k) -
         (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀ + MvPolynomial.C d₀) * (u_ex + MvPolynomial.C α₀) * (l₀ + MvPolynomial.C c₀)) = M * l₀ := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have h3_of : ∀ (L : MvPolynomial (Fin 7) F) (d α c : F), L.IsHomogeneous 1 →
      MvPolynomial.homogeneousComponent 3 ((xy + L + MvPolynomial.C d) * (u_ex + MvPolynomial.C α) * (l₀ + MvPolynomial.C c)) =
        xy * (c • u_ex + α • l₀) + L * u_ex * l₀ := by
    intro L d α c hL
    have hsp : (xy + L + MvPolynomial.C d) * (u_ex + MvPolynomial.C α) * (l₀ + MvPolynomial.C c) =
        xy * u_ex * l₀ + (xy * (c • u_ex + α • l₀) + L * u_ex * l₀) +
        ((α * c) • xy + L * (c • u_ex + α • l₀) + d • (u_ex * l₀)) +
        (d • (c • u_ex + α • l₀) + (α * c) • L) + MvPolynomial.C (d * α * c) := by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
    have hm : ∀ (m : ℕ) {n : ℕ} {q : MvPolynomial (Fin 7) F}, q.IsHomogeneous n → m ≠ n →
        MvPolynomial.homogeneousComponent m q = 0 := fun m _ _ hq hmn =>
      (MvPolynomial.homogeneousComponent_of_mem hq).trans (ite_eq_right hmn)
    rw [hsp]
    simp only [map_add,
      MvPolynomial.homogeneousComponent_eq_self ((hxy.mul ((isHomogeneous_smul c hu_ex).add (isHomogeneous_smul α hl))).add ((hL.mul hu_ex).mul hl)),
      hm 3 ((hxy.mul hu_ex).mul hl) (by decide),
      hm 3 (((isHomogeneous_smul (α * c) hxy).add (hL.mul ((isHomogeneous_smul c hu_ex).add (isHomogeneous_smul α hl)))).add (isHomogeneous_smul d (hu_ex.mul hl))) (by decide),
      hm 3 ((isHomogeneous_smul d ((isHomogeneous_smul c hu_ex).add (isHomogeneous_smul α hl))).add (isHomogeneous_smul (α * c) hL)) (by decide),
      hm 3 (MvPolynomial.isHomogeneous_C (Fin 7) (d * α * c)) (by decide)]; abel
  have h3_zero : MvPolynomial.homogeneousComponent 3
      ((xy + L_k + MvPolynomial.C d_k) * (u_ex + MvPolynomial.C α_k) * (l₀ + MvPolynomial.C c_k) -
       (xy + L₀ + MvPolynomial.C d₀) * (u_ex + MvPolynomial.C α₀) * (l₀ + MvPolynomial.C c₀)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 3 _ (lt_of_le_of_lt hdiff (by decide))
  rw [map_sub, h3_of L_k d_k α_k c_k hLk, h3_of L₀ d₀ α₀ c₀ hL₀] at h3_zero
  have hlp : Prime l₀ := mvPolynomial_prime_of_totalDegree_one (hl.totalDegree hl0)
  have hu_p : Prime u_ex := mvPolynomial_prime_of_totalDegree_one (hu_ex.totalDegree hu_ne)
  have hdvd_l : l₀ ∣ xy * (MvPolynomial.C (c_k - c₀) * u_ex) := by
    refine ⟨-(α_k - α₀) • xy - (L_k - L₀) * u_ex, ?_⟩
    have h' : xy * (MvPolynomial.C (c_k - c₀) * u_ex) + ((α_k - α₀) • xy + (L_k - L₀) * u_ex) * l₀ = 0 := by
      calc xy * (MvPolynomial.C (c_k - c₀) * u_ex) + ((α_k - α₀) • xy + (L_k - L₀) * u_ex) * l₀
          = (xy * (c_k • u_ex + α_k • l₀) + L_k * u_ex * l₀) -
            (xy * (c₀ • u_ex + α₀ • l₀) + L₀ * u_ex * l₀) := by
              simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub]; ring
        _ = 0 := h3_zero
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_neg] at h' ⊢
    linear_combination h'
  have hc_eq : c_k = c₀ := by
    rcases hlp.dvd_or_dvd hdvd_l with hxy_d | hrest
    · exact absurd hxy_d (not_dvd_X0_or_X1 hl hl0 hn0 hn1)
    · rcases hlp.dvd_or_dvd hrest with hC | hu_d
      · exact sub_eq_zero.mp (prime_dvd_C_eq_zero hl hl0 hC)
      · exfalso; obtain ⟨q, hq⟩ := hu_d
        rcases hu_p.irreducible.isUnit_or_isUnit hq with h1u | hqu
        · exact hlp.not_isUnit h1u
        · obtain ⟨uc, huc⟩ := hqu; exact hnu ⟨uc, by rw [hq, huc]⟩
  have hL_eq : L_k - L₀ = -(α_k - α₀) • v_ex := by
    have hEq' : ((α_k - α₀) • v_ex + (L_k - L₀)) * u_ex * l₀ = 0 := by
      calc ((α_k - α₀) • v_ex + (L_k - L₀)) * u_ex * l₀
          = (α_k - α₀) • (u_ex * v_ex) * l₀ + (L_k - L₀) * u_ex * l₀ := by
              simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
        _ = (xy * (c_k • u_ex + α_k • l₀) + L_k * u_ex * l₀) -
            (xy * (c₀ • u_ex + α₀ • l₀) + L₀ * u_ex * l₀) := by
              rw [huv, hc_eq]; simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub]; ring
        _ = 0 := h3_zero
    have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp hEq').resolve_right hl0)).resolve_right hu_ne
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_neg] at h1 ⊢
    linear_combination h1
  let M : MvPolynomial (Fin 7) F := (d_k - d₀) • u_ex + (α_k - α₀) • L₀ + (α_k * (α₀ - α_k)) • v_ex
  have hM : M.IsHomogeneous 1 :=
    ((isHomogeneous_smul _ hu_ex).add (isHomogeneous_smul _ hL₀)).add (isHomogeneous_smul _ hv_ex)
  have hP_diff_eq : (xy + L_k + MvPolynomial.C d_k) * (u_ex + MvPolynomial.C α_k) * (l₀ + MvPolynomial.C c_k) -
      (xy + L₀ + MvPolynomial.C d₀) * (u_ex + MvPolynomial.C α₀) * (l₀ + MvPolynomial.C c₀) =
      (M + MvPolynomial.C (α_k * d_k - α₀ * d₀)) * (l₀ + MvPolynomial.C c₀) := by
    have hLk' : L_k = L₀ - MvPolynomial.C (α_k - α₀) * v_ex := by
      have := hL_eq
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_neg] at this
      rw [map_sub]
      linear_combination this
    rw [hc_eq, hLk']
    dsimp only [M]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_mul]
    calc (xy + (L₀ - (MvPolynomial.C α_k - MvPolynomial.C α₀) * v_ex) + MvPolynomial.C d_k) *
          (u_ex + MvPolynomial.C α_k) * (l₀ + MvPolynomial.C c₀) -
          (xy + L₀ + MvPolynomial.C d₀) * (u_ex + MvPolynomial.C α₀) * (l₀ + MvPolynomial.C c₀)
        = (((xy - u_ex * v_ex) * (MvPolynomial.C α_k - MvPolynomial.C α₀)) +
            ((MvPolynomial.C d_k - MvPolynomial.C d₀) * u_ex + (MvPolynomial.C α_k - MvPolynomial.C α₀) * L₀ +
              MvPolynomial.C α_k * (MvPolynomial.C α₀ - MvPolynomial.C α_k) * v_ex +
              (MvPolynomial.C α_k * MvPolynomial.C d_k - MvPolynomial.C α₀ * MvPolynomial.C d₀))) * (l₀ + MvPolynomial.C c₀) := by ring
      _ = _ := by rw [huv, sub_self, zero_mul, zero_add]
  refine ⟨M, hM, ?_⟩
  rw [hP_diff_eq]
  have hsp : (M + MvPolynomial.C (α_k * d_k - α₀ * d₀)) * (l₀ + MvPolynomial.C c₀) =
      M * l₀ + (c₀ • M + (α_k * d_k - α₀ * d₀) • l₀) + MvPolynomial.C ((α_k * d_k - α₀ * d₀) * c₀) := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
  rw [hsp, map_add, map_add, MvPolynomial.homogeneousComponent_eq_self (hM.mul hl),
    (MvPolynomial.homogeneousComponent_of_mem ((isHomogeneous_smul c₀ hM).add (isHomogeneous_smul _ hl))).trans
      (ite_eq_right (by decide)),
    (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ _)).trans (ite_eq_right (by decide)),
    add_zero, add_zero]

private lemma d4_m_other_0_22_diff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {L_k1 L_k2 L₀1 L₀2 : MvPolynomial (Fin 7) F}
    (hLk1 : L_k1.IsHomogeneous 1) (hLk2 : L_k2.IsHomogeneous 1)
    (hL₀1 : L₀1.IsHomogeneous 1) (hL₀2 : L₀2.IsHomogeneous 1)
    {d_k1 d_k2 d₀1 d₀2 : F}
    (hdiff : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k1 + MvPolynomial.C d_k1) *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L_k2 + MvPolynomial.C d_k2) -
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀1 + MvPolynomial.C d₀1) *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀2 + MvPolynomial.C d₀2)).totalDegree ≤ 2) :
    let u_k := (2 : F)⁻¹ • (L_k1 - L_k2)
    let u₀ := (2 : F)⁻¹ • (L₀1 - L₀2)
    MvPolynomial.homogeneousComponent 2
      ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k1 + MvPolynomial.C d_k1) *
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L_k2 + MvPolynomial.C d_k2) -
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀1 + MvPolynomial.C d₀1) *
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀2 + MvPolynomial.C d₀2)) =
      (d_k1 + d_k2 - d₀1 - d₀2) • (MvPolynomial.X 0 * MvPolynomial.X 1) - (u_k * u_k - u₀ * u₀) := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have hxy_ne : xy ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have hexp : ∀ (L1 L2 : MvPolynomial (Fin 7) F) (d1 d2 : F), L1.IsHomogeneous 1 → L2.IsHomogeneous 1 →
      MvPolynomial.homogeneousComponent 3 ((xy + L1 + MvPolynomial.C d1) * (xy + L2 + MvPolynomial.C d2)) =
        xy * (L1 + L2) ∧
      MvPolynomial.homogeneousComponent 2 ((xy + L1 + MvPolynomial.C d1) * (xy + L2 + MvPolynomial.C d2)) =
        (d1 + d2) • xy + L1 * L2 := by
    intro L1 L2 d1 d2 h1 h2'
    have hsp : (xy + L1 + MvPolynomial.C d1) * (xy + L2 + MvPolynomial.C d2) =
        xy * xy + xy * (L1 + L2) + ((d1 + d2) • xy + L1 * L2) +
        (d2 • L1 + d1 • L2) + MvPolynomial.C (d1 * d2) := by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul]; ring
    have hm : ∀ (m : ℕ) {n : ℕ} {q : MvPolynomial (Fin 7) F}, q.IsHomogeneous n → m ≠ n →
        MvPolynomial.homogeneousComponent m q = 0 := fun m _ _ hq hmn =>
      (MvPolynomial.homogeneousComponent_of_mem hq).trans (ite_eq_right hmn)
    rw [hsp]
    constructor
    · simp only [map_add, MvPolynomial.homogeneousComponent_eq_self (hxy.mul (h1.add h2')),
        hm 3 (hxy.mul hxy) (by decide), hm 3 ((isHomogeneous_smul _ hxy).add (h1.mul h2')) (by decide),
        hm 3 ((isHomogeneous_smul _ h1).add (isHomogeneous_smul _ h2')) (by decide),
        hm 3 (MvPolynomial.isHomogeneous_C _ _) (by decide)]; abel
    · simp only [map_add, MvPolynomial.homogeneousComponent_eq_self ((isHomogeneous_smul _ hxy).add (h1.mul h2')),
        hm 2 (hxy.mul hxy) (by decide), hm 2 (hxy.mul (h1.add h2')) (by decide),
        hm 2 ((isHomogeneous_smul _ h1).add (isHomogeneous_smul _ h2')) (by decide),
        hm 2 (MvPolynomial.isHomogeneous_C _ _) (by decide)]; abel
  have h3_zero : MvPolynomial.homogeneousComponent 3
      ((xy + L_k1 + MvPolynomial.C d_k1) * (xy + L_k2 + MvPolynomial.C d_k2) -
       (xy + L₀1 + MvPolynomial.C d₀1) * (xy + L₀2 + MvPolynomial.C d₀2)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 3 _ (lt_of_le_of_lt hdiff (by decide))
  rw [map_sub, (hexp L_k1 L_k2 d_k1 d_k2 hLk1 hLk2).1, (hexp L₀1 L₀2 d₀1 d₀2 hL₀1 hL₀2).1,
    ← mul_sub, mul_eq_zero] at h3_zero
  have hsum_eq : L_k1 + L_k2 = L₀1 + L₀2 := sub_eq_zero.mp (h3_zero.resolve_left hxy_ne)
  rw [map_sub, (hexp L_k1 L_k2 d_k1 d_k2 hLk1 hLk2).2, (hexp L₀1 L₀2 d₀1 d₀2 hL₀1 hL₀2).2]
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hmul_sub : L_k1 * L_k2 - L₀1 * L₀2 =
      -(((2 : F)⁻¹ • (L_k1 - L_k2)) * ((2 : F)⁻¹ • (L_k1 - L_k2)) -
        ((2 : F)⁻¹ • (L₀1 - L₀2)) * ((2 : F)⁻¹ • (L₀1 - L₀2))) := by
    apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr h4ne)
    have h4c : (MvPolynomial.C (4 : F) : MvPolynomial (Fin 7) F) *
        (MvPolynomial.C (2 : F)⁻¹ * MvPolynomial.C (2 : F)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, show (4 : F) * ((2 : F)⁻¹ * (2 : F)⁻¹) = (2 * 2⁻¹) * (2 * 2⁻¹) by ring,
        mul_inv_cancel₀ h2, mul_one, map_one]
    have hc4_nat : (MvPolynomial.C (4 : F) : MvPolynomial (Fin 7) F) = 4 := by
      rw [show (4 : F) = 1 + 1 + 1 + 1 by ring, map_add, map_add, map_add, map_one]; norm_num
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    calc (MvPolynomial.C (4 : F) : MvPolynomial (Fin 7) F) * (L_k1 * L_k2 - L₀1 * L₀2)
        = ((L_k1 + L_k2) * (L_k1 + L_k2) - (L_k1 - L_k2) * (L_k1 - L_k2)) -
          ((L₀1 + L₀2) * (L₀1 + L₀2) - (L₀1 - L₀2) * (L₀1 - L₀2)) := by rw [hc4_nat]; ring
      _ = -(1 * (L_k1 - L_k2) * (L_k1 - L_k2) - 1 * (L₀1 - L₀2) * (L₀1 - L₀2)) := by rw [hsum_eq]; ring
      _ = (MvPolynomial.C (4 : F) : MvPolynomial (Fin 7) F) * -((MvPolynomial.C (2 : F)⁻¹ * (L_k1 - L_k2)) *
            (MvPolynomial.C (2 : F)⁻¹ * (L_k1 - L_k2)) -
            (MvPolynomial.C (2 : F)⁻¹ * (L₀1 - L₀2)) * (MvPolynomial.C (2 : F)⁻¹ * (L₀1 - L₀2))) := by
          rw [← h4c]; ring
  dsimp only [xy]
  rw [show (d_k1 + d_k2) • (MvPolynomial.X 0 * MvPolynomial.X 1) + L_k1 * L_k2 -
      ((d₀1 + d₀2) • (MvPolynomial.X 0 * MvPolynomial.X 1) + L₀1 * L₀2) =
      (d_k1 + d_k2 - d₀1 - d₀2) • (MvPolynomial.X 0 * MvPolynomial.X 1) + (L_k1 * L_k2 - L₀1 * L₀2) by
    simp only [sub_smul, add_smul]; abel, hmul_sub, ← sub_eq_add_neg]

/-- **Characteristic-free hom₂ identity for subcase `D = 4`, `(v_x, v_y) = (2, 2)`** (used in the
    characteristic-2 branch, Lemma 6.2(1) in the paper). If `hom₃` of the difference vanishes then
    `L_{k,1} + L_{k,2} = L_{0,1} + L_{0,2}`, and hence
    `L_{k,1} L_{k,2} - L_{0,1} L_{0,2} = (L_{k,1} - L_{0,1}) (L_{k,2} - L_{0,1})`; no division by `2`. -/
private lemma d4_m_other_0_22_diff_prod {F : Type*} [Field F]
    {L_k1 L_k2 L₀1 L₀2 : MvPolynomial (Fin 7) F}
    (hLk1 : L_k1.IsHomogeneous 1) (hLk2 : L_k2.IsHomogeneous 1)
    (hL₀1 : L₀1.IsHomogeneous 1) (hL₀2 : L₀2.IsHomogeneous 1)
    {d_k1 d_k2 d₀1 d₀2 : F}
    (hdiff : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k1 + MvPolynomial.C d_k1) *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L_k2 + MvPolynomial.C d_k2) -
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀1 + MvPolynomial.C d₀1) *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀2 + MvPolynomial.C d₀2)).totalDegree ≤ 2) :
    MvPolynomial.homogeneousComponent 2
      ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k1 + MvPolynomial.C d_k1) *
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L_k2 + MvPolynomial.C d_k2) -
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀1 + MvPolynomial.C d₀1) *
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀2 + MvPolynomial.C d₀2)) =
      (d_k1 + d_k2 - d₀1 - d₀2) • (MvPolynomial.X 0 * MvPolynomial.X 1) +
        (L_k1 - L₀1) * (L_k2 - L₀1) := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have hxy_ne : xy ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have hexp : ∀ (L1 L2 : MvPolynomial (Fin 7) F) (d1 d2 : F), L1.IsHomogeneous 1 → L2.IsHomogeneous 1 →
      MvPolynomial.homogeneousComponent 3 ((xy + L1 + MvPolynomial.C d1) * (xy + L2 + MvPolynomial.C d2)) =
        xy * (L1 + L2) ∧
      MvPolynomial.homogeneousComponent 2 ((xy + L1 + MvPolynomial.C d1) * (xy + L2 + MvPolynomial.C d2)) =
        (d1 + d2) • xy + L1 * L2 := by
    intro L1 L2 d1 d2 h1 h2'
    have hsp : (xy + L1 + MvPolynomial.C d1) * (xy + L2 + MvPolynomial.C d2) =
        xy * xy + xy * (L1 + L2) + ((d1 + d2) • xy + L1 * L2) +
        (d2 • L1 + d1 • L2) + MvPolynomial.C (d1 * d2) := by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul]; ring
    have hm : ∀ (m : ℕ) {n : ℕ} {q : MvPolynomial (Fin 7) F}, q.IsHomogeneous n → m ≠ n →
        MvPolynomial.homogeneousComponent m q = 0 := fun m _ _ hq hmn =>
      (MvPolynomial.homogeneousComponent_of_mem hq).trans (ite_eq_right hmn)
    rw [hsp]
    constructor
    · simp only [map_add, MvPolynomial.homogeneousComponent_eq_self (hxy.mul (h1.add h2')),
        hm 3 (hxy.mul hxy) (by decide), hm 3 ((isHomogeneous_smul _ hxy).add (h1.mul h2')) (by decide),
        hm 3 ((isHomogeneous_smul _ h1).add (isHomogeneous_smul _ h2')) (by decide),
        hm 3 (MvPolynomial.isHomogeneous_C _ _) (by decide)]; abel
    · simp only [map_add, MvPolynomial.homogeneousComponent_eq_self ((isHomogeneous_smul _ hxy).add (h1.mul h2')),
        hm 2 (hxy.mul hxy) (by decide), hm 2 (hxy.mul (h1.add h2')) (by decide),
        hm 2 ((isHomogeneous_smul _ h1).add (isHomogeneous_smul _ h2')) (by decide),
        hm 2 (MvPolynomial.isHomogeneous_C _ _) (by decide)]; abel
  have h3_zero : MvPolynomial.homogeneousComponent 3
      ((xy + L_k1 + MvPolynomial.C d_k1) * (xy + L_k2 + MvPolynomial.C d_k2) -
       (xy + L₀1 + MvPolynomial.C d₀1) * (xy + L₀2 + MvPolynomial.C d₀2)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 3 _ (lt_of_le_of_lt hdiff (by decide))
  rw [map_sub, (hexp L_k1 L_k2 d_k1 d_k2 hLk1 hLk2).1, (hexp L₀1 L₀2 d₀1 d₀2 hL₀1 hL₀2).1,
    ← mul_sub, mul_eq_zero] at h3_zero
  have hsum_eq : L_k1 + L_k2 = L₀1 + L₀2 := sub_eq_zero.mp (h3_zero.resolve_left hxy_ne)
  rw [map_sub, (hexp L_k1 L_k2 d_k1 d_k2 hLk1 hLk2).2, (hexp L₀1 L₀2 d₀1 d₀2 hL₀1 hL₀2).2]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_sub]
  linear_combination L₀1 * hsum_eq

private lemma d5_m_xy_2_one_class_diff {F : Type*} [Field F] {D : ℕ} (hD5 : 5 ≤ D)
    {L_k L₀ l₀ : MvPolynomial (Fin 7) F}
    (hLk : L_k.IsHomogeneous 1) (hL₀ : L₀.IsHomogeneous 1)
    (hl : l₀.IsHomogeneous 1) (hl0 : l₀ ≠ 0) (hn0 : ¬ Associated l₀ (MvPolynomial.X 0))
    (hn1 : ¬ Associated l₀ (MvPolynomial.X 1))
    {d_k d₀ : F} {as_k as₀ : List F} (hlen_k : as_k.length = D - 2) (hlen_0 : as₀.length = D - 2)
    (hdiff : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k + MvPolynomial.C d_k) *
        (as_k.map (fun a => l₀ + MvPolynomial.C a)).prod -
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀ + MvPolynomial.C d₀) *
        (as₀.map (fun a => l₀ + MvPolynomial.C a)).prod).totalDegree ≤ 2) :
    ∃ c : F, MvPolynomial.homogeneousComponent 2
      ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_k + MvPolynomial.C d_k) *
        (as_k.map (fun a => l₀ + MvPolynomial.C a)).prod -
       (MvPolynomial.X 0 * MvPolynomial.X 1 + L₀ + MvPolynomial.C d₀) *
        (as₀.map (fun a => l₀ + MvPolynomial.C a)).prod) = c • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have hxy_ne : xy ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  let B := fun (as : List F) => (as.map (fun a => l₀ + MvPolynomial.C a)).prod
  have hdiff' : ((xy + L_k + MvPolynomial.C d_k) * B as_k - (xy + L₀ + MvPolynomial.C d₀) * B as₀).totalDegree ≤ 2 :=
    hdiff
  have hB_sum : ∀ (as : List F), ∃ e : ℕ → F, e as.length = 1 ∧
      B as = ∑ i ∈ Finset.range (as.length + 1), MvPolynomial.C (e i) * l₀ ^ i := by
    intro as
    induction as with
    | nil =>
      refine ⟨fun i => if i = 0 then 1 else 0, rfl, ?_⟩
      simp [B]
    | cons a as ih =>
      obtain ⟨e, he_top, hsum⟩ := ih
      let e' : ℕ → F := fun i => (if i = 0 then 0 else e (i - 1)) + (if i ≤ as.length then a * e i else 0)
      refine ⟨e', ?_, ?_⟩
      · simp [e', List.length_cons, he_top]
      · have hB_eq : B (a :: as) = l₀ * B as + MvPolynomial.C a * B as := by
          dsimp [B]; rw [List.map_cons, List.prod_cons, add_mul, mul_comm (MvPolynomial.C a)]
        rw [hB_eq, hsum, List.length_cons]
        have h1 : l₀ * ∑ i ∈ Finset.range (as.length + 1), MvPolynomial.C (e i) * l₀ ^ i =
            ∑ i ∈ Finset.range (as.length + 2), MvPolynomial.C (if i = 0 then 0 else e (i - 1)) * l₀ ^ i := by
          rw [Finset.mul_sum]; symm; rw [Finset.sum_range_succ']
          rw [ite_eq_left rfl, map_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, pow_succ']; ring
        have h2 : MvPolynomial.C a * ∑ i ∈ Finset.range (as.length + 1), MvPolynomial.C (e i) * l₀ ^ i =
            ∑ i ∈ Finset.range (as.length + 2), MvPolynomial.C (if i ≤ as.length then a * e i else 0) * l₀ ^ i := by
          rw [Finset.mul_sum]; symm; rw [Finset.sum_range_succ]
          rw [ite_eq_right (Nat.not_succ_le_self _), map_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle : i ≤ as.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [ite_eq_left hle, map_mul, mul_assoc]
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [e', map_add, add_mul]
  obtain ⟨e_k, hek_top, hBk⟩ := hB_sum as_k
  obtain ⟨e₀, he0_top, hB₀⟩ := hB_sum as₀
  rw [hlen_k] at hek_top hBk
  rw [hlen_0] at he0_top hB₀
  have hm := fun {m n : ℕ} {q : MvPolynomial (Fin 7) F} (hq : q.IsHomogeneous n) (hmn : m ≠ n) =>
    (MvPolynomial.homogeneousComponent_of_mem hq).trans (ite_eq_right hmn)
  have hcomp_prod : ∀ (L : MvPolynomial (Fin 7) F) (d : F) (e : ℕ → F),
      L.IsHomogeneous 1 → e (D - 2) = 1 →
      MvPolynomial.homogeneousComponent (D - 1) ((xy + L + MvPolynomial.C d) *
          ∑ i ∈ Finset.range (D - 2 + 1), MvPolynomial.C (e i) * l₀ ^ i) =
        MvPolynomial.C (e (D - 3)) * xy * l₀ ^ (D - 3) + L * l₀ ^ (D - 2) ∧
      MvPolynomial.homogeneousComponent (D - 2) ((xy + L + MvPolynomial.C d) *
          ∑ i ∈ Finset.range (D - 2 + 1), MvPolynomial.C (e i) * l₀ ^ i) =
        MvPolynomial.C (e (D - 4)) * xy * l₀ ^ (D - 4) + L * (MvPolynomial.C (e (D - 3)) * l₀ ^ (D - 3)) +
          MvPolynomial.C d * l₀ ^ (D - 2) := by
    intro L d e hL he_top
    set S := ∑ i ∈ Finset.range (D - 2 + 1), MvPolynomial.C (e i) * l₀ ^ i
    have hsplit : (xy + L + MvPolynomial.C d) * S = xy * S + L * S + MvPolynomial.C d * S := by ring
    have hhom_i : ∀ i : ℕ, (MvPolynomial.C (e i) * l₀ ^ i).IsHomogeneous i := fun i => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 7) (e i)).mul (hl.pow i)
    have hxy_d : ∀ j (hj : 2 ≤ j) (hj2 : j - 2 < D - 2 + 1),
        MvPolynomial.homogeneousComponent j (xy * S) = MvPolynomial.C (e (j - 2)) * xy * l₀ ^ (j - 2) := fun j hj hj2 => by
      dsimp only [S]; rw [Finset.mul_sum, map_sum, Finset.sum_eq_single (j - 2)]
      · have hj_eq : j = 2 + (j - 2) := by omega
        conv_lhs => arg 1; rw [hj_eq]
        rw [MvPolynomial.homogeneousComponent_eq_self (hxy.mul (hhom_i (j - 2)))]; ring
      · intro i _ hi
        exact hm (hxy.mul (hhom_i i)) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr hj2) h
    have hL_d : ∀ j (hj : 1 ≤ j) (hj1 : j - 1 < D - 2 + 1),
        MvPolynomial.homogeneousComponent j (L * S) = L * (MvPolynomial.C (e (j - 1)) * l₀ ^ (j - 1)) := fun j hj hj1 => by
      dsimp only [S]; rw [Finset.mul_sum, map_sum, Finset.sum_eq_single (j - 1)]
      · have hj_eq : j = 1 + (j - 1) := by omega
        conv_lhs => arg 1; rw [hj_eq]
        exact MvPolynomial.homogeneousComponent_eq_self (hL.mul (hhom_i (j - 1)))
      · intro i _ hi; exact hm (hL.mul (hhom_i i)) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr hj1) h
    constructor
    · rw [hsplit, map_add, map_add]
      have hC0 : MvPolynomial.homogeneousComponent (D - 1) (MvPolynomial.C d * S) = 0 := by
        dsimp only [S]; rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact hm ((MvPolynomial.isHomogeneous_C _ _).mul (hhom_i i)) (by omega)
      rw [hxy_d (D - 1) (by omega) (by omega), hL_d (D - 1) (by omega) (by omega), hC0, add_zero]
      rw [show D - 1 - 2 = D - 3 by omega, show D - 1 - 1 = D - 2 by omega, he_top, map_one, one_mul]
    · rw [hsplit, map_add, map_add]
      have hC2 : MvPolynomial.homogeneousComponent (D - 2) (MvPolynomial.C d * S) = MvPolynomial.C d * l₀ ^ (D - 2) := by
        dsimp only [S]; rw [Finset.mul_sum, map_sum, Finset.sum_eq_single (D - 2)]
        · rw [he_top, map_one, one_mul, MvPolynomial.homogeneousComponent_eq_self]
          simpa using (MvPolynomial.isHomogeneous_C (Fin 7) d).mul (hl.pow (D - 2))
        · intro i _ hi; exact hm ((MvPolynomial.isHomogeneous_C _ _).mul (hhom_i i)) (by omega)
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hxy_d (D - 2) (by omega) (by omega), hL_d (D - 2) (by omega) (by omega), hC2]
      rw [show D - 2 - 2 = D - 4 by omega, show D - 2 - 1 = D - 3 by omega]
  have hD1_zero : MvPolynomial.homogeneousComponent (D - 1)
      ((xy + L_k + MvPolynomial.C d_k) * B as_k - (xy + L₀ + MvPolynomial.C d₀) * B as₀) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (D - 1) _ (lt_of_le_of_lt hdiff' (by omega))
  have hD2_zero : MvPolynomial.homogeneousComponent (D - 2)
      ((xy + L_k + MvPolynomial.C d_k) * B as_k - (xy + L₀ + MvPolynomial.C d₀) * B as₀) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (D - 2) _ (lt_of_le_of_lt hdiff' (by omega))
  rw [hBk, hB₀, map_sub, (hcomp_prod L_k d_k e_k hLk hek_top).1,
    (hcomp_prod L₀ d₀ e₀ hL₀ he0_top).1] at hD1_zero
  rw [hBk, hB₀, map_sub, (hcomp_prod L_k d_k e_k hLk hek_top).2,
    (hcomp_prod L₀ d₀ e₀ hL₀ he0_top).2] at hD2_zero
  have hlp : Prime l₀ := mvPolynomial_prime_of_totalDegree_one (hl.totalDegree hl0)
  have h1_cancel : MvPolynomial.C (e_k (D - 3) - e₀ (D - 3)) * xy + (L_k - L₀) * l₀ = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero (D - 3) hl0)
    rw [mul_zero]
    calc l₀ ^ (D - 3) * (MvPolynomial.C (e_k (D - 3) - e₀ (D - 3)) * xy + (L_k - L₀) * l₀)
        = (MvPolynomial.C (e_k (D - 3)) * xy * l₀ ^ (D - 3) + L_k * l₀ ^ (D - 2)) -
          (MvPolynomial.C (e₀ (D - 3)) * xy * l₀ ^ (D - 3) + L₀ * l₀ ^ (D - 2)) := by
            rw [show D - 2 = (D - 3) + 1 by omega, pow_succ, map_sub]; ring
      _ = 0 := hD1_zero
  have hdvd1 : l₀ ∣ xy * MvPolynomial.C (e_k (D - 3) - e₀ (D - 3)) :=
    ⟨-(L_k - L₀), by linear_combination h1_cancel⟩
  have he3_eq : e_k (D - 3) = e₀ (D - 3) := by
    rcases hlp.dvd_or_dvd hdvd1 with hxy_d | hC_d
    · exact absurd hxy_d (not_dvd_X0_or_X1 hl hl0 hn0 hn1)
    · exact sub_eq_zero.mp (prime_dvd_C_eq_zero hl hl0 hC_d)
  have hL_eq : L_k = L₀ := by
    rw [he3_eq, sub_self, map_zero, zero_mul, zero_add] at h1_cancel
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1_cancel).resolve_right hl0)
  have h2_cancel : MvPolynomial.C (e_k (D - 4) - e₀ (D - 4)) * xy + MvPolynomial.C (d_k - d₀) * l₀ ^ 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero (D - 4) hl0)
    rw [mul_zero]
    rw [hL_eq, he3_eq] at hD2_zero
    calc l₀ ^ (D - 4) * (MvPolynomial.C (e_k (D - 4) - e₀ (D - 4)) * xy + MvPolynomial.C (d_k - d₀) * l₀ ^ 2)
        = (MvPolynomial.C (e_k (D - 4)) * xy * l₀ ^ (D - 4) + L₀ * (MvPolynomial.C (e₀ (D - 3)) * l₀ ^ (D - 3)) +
            MvPolynomial.C d_k * l₀ ^ (D - 2)) -
          (MvPolynomial.C (e₀ (D - 4)) * xy * l₀ ^ (D - 4) + L₀ * (MvPolynomial.C (e₀ (D - 3)) * l₀ ^ (D - 3)) +
            MvPolynomial.C d₀ * l₀ ^ (D - 2)) := by
            rw [show D - 2 = (D - 4) + 2 by omega, pow_add, map_sub, map_sub]; ring
      _ = 0 := hD2_zero
  have hdvd2 : l₀ ∣ xy * MvPolynomial.C (e_k (D - 4) - e₀ (D - 4)) :=
    ⟨-MvPolynomial.C (d_k - d₀) * l₀, by linear_combination h2_cancel⟩
  have he4_eq : e_k (D - 4) = e₀ (D - 4) := by
    rcases hlp.dvd_or_dvd hdvd2 with hxy_d | hC_d
    · exact absurd hxy_d (not_dvd_X0_or_X1 hl hl0 hn0 hn1)
    · exact sub_eq_zero.mp (prime_dvd_C_eq_zero hl hl0 hC_d)
  have hd_eq : d_k = d₀ := by
    rw [he4_eq, sub_self, map_zero, zero_mul, zero_add, mul_eq_zero] at h2_cancel
    have hC0 := h2_cancel.resolve_right (pow_ne_zero 2 hl0)
    exact sub_eq_zero.mp (by simpa using congrArg (MvPolynomial.eval 0) hC0)
  have hQ_eq : (xy + L_k + MvPolynomial.C d_k) * B as_k - (xy + L₀ + MvPolynomial.C d₀) * B as₀ =
      (xy + L₀ + MvPolynomial.C d₀) * (B as_k - B as₀) := by
    rw [hL_eq, hd_eq]; ring
  have hQ2 : MvPolynomial.homogeneousComponent 2 (xy + L₀ + MvPolynomial.C d₀) = xy := by
    rw [map_add, map_add, MvPolynomial.homogeneousComponent_eq_self hxy,
      hm hL₀ (by decide), hm (MvPolynomial.isHomogeneous_C _ _) (by decide), add_zero, add_zero]
  have hQ_ne : xy + L₀ + MvPolynomial.C d₀ ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.homogeneousComponent 2) h0
    rw [hQ2, map_zero] at this
    exact hxy_ne this
  have hQ_deg2 : (xy + L₀ + MvPolynomial.C d₀).totalDegree = 2 := by
    apply le_antisymm
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hxy.totalDegree hxy_ne).le (hL₀.totalDegree_le.trans (by omega))))
        (by rw [MvPolynomial.totalDegree_C]; omega))
    · by_contra hlt
      have hlt' : (xy + L₀ + MvPolynomial.C d₀).totalDegree < 2 := Nat.lt_of_not_ge hlt
      have := MvPolynomial.homogeneousComponent_eq_zero 2 _ hlt'
      rw [hQ2] at this
      exact hxy_ne this
  have hB_deg0 : ∃ c : F, B as_k - B as₀ = MvPolynomial.C c := by
    by_cases hBz : B as_k - B as₀ = 0
    · exact ⟨0, by simp [hBz]⟩
    · have hmul := totalDegree_mul_eq hQ_ne hBz
      rw [← hQ_eq, hQ_deg2] at hmul
      have hle2 : 2 + (B as_k - B as₀).totalDegree ≤ 2 := hmul ▸ hdiff'
      have hdeg0 : (B as_k - B as₀).totalDegree = 0 := by omega
      have hsum0 : MvPolynomial.homogeneousComponent 0 (B as_k - B as₀) = B as_k - B as₀ := by
        have hs := MvPolynomial.sum_homogeneousComponent (B as_k - B as₀)
        rwa [hdeg0, Finset.range_one, Finset.sum_singleton] at hs
      rw [← hsum0, MvPolynomial.homogeneousComponent_zero]
      exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hB_deg0
  refine ⟨c, ?_⟩
  rw [hQ_eq, hc, show (xy + L₀ + MvPolynomial.C d₀) * MvPolynomial.C c =
      c • xy + c • L₀ + MvPolynomial.C (d₀ * c) by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring,
    map_add, map_add, MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_smul c hxy),
    hm (isHomogeneous_smul c hL₀) (by decide), hm (MvPolynomial.isHomogeneous_C _ _) (by decide)]; abel

private def orbit3aWeight : Fin 7 → ℕ := fun i => if i.val < 2 then 1 else 2

private noncomputable def liftZ (F : Type*) [CommRing F] :
    MvPolynomial (Fin 5) F →ₐ[F] MvPolynomial (Fin 7) F :=
  MvPolynomial.aeval fun j : Fin 5 => MvPolynomial.X (![2, 3, 4, 5, 6] j)

private lemma evalXY0_liftZ {F : Type*} [CommRing F] (q : MvPolynomial (Fin 5) F) :
    evalXY0 F (liftZ F q) = q := by
  have hcomp : (evalXY0 F).comp (liftZ F) = AlgHom.id F (MvPolynomial (Fin 5) F) :=
    MvPolynomial.algHom_ext fun j => by fin_cases j <;> simp [evalXY0, liftZ]
  exact congrArg (fun f : MvPolynomial (Fin 5) F →ₐ[F] MvPolynomial (Fin 5) F => f q) hcomp

private lemma liftZ_isHomogeneous_one_weight2 {F : Type*} [CommRing F]
    {q : MvPolynomial (Fin 5) F} (hq : q.IsHomogeneous 1) :
    (liftZ F q).IsWeightedHomogeneous orbit3aWeight 2 := by
  have hq0 : q.coeff 0 = 0 := by
    by_contra hc
    have := hq hc
    simp at this
  have heq := eq_C_add_sum_X_of_totalDegree_le_one hq.totalDegree_le
  rw [hq0, map_zero, zero_add] at heq
  rw [heq, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  change MvPolynomial.IsWeightedHomogeneous orbit3aWeight
    (MvPolynomial.C (q.coeff (Finsupp.single j 1)) * liftZ F (MvPolynomial.X j)) 2
  rw [← zero_add 2]
  refine (MvPolynomial.isWeightedHomogeneous_C _ _).mul ?_
  rw [liftZ, MvPolynomial.aeval_X]
  fin_cases j <;> exact MvPolynomial.isWeightedHomogeneous_X F orbit3aWeight _

private lemma isHomogeneous_one_split_xy {F : Type*} [CommRing F]
    {L : MvPolynomial (Fin 7) F} (hL : L.IsHomogeneous 1) :
    ∃ c₀ c₁ : F, L = c₀ • MvPolynomial.X 0 + c₁ • MvPolynomial.X 1 + liftZ F (evalXY0 F L) := by
  have hL0 : L.coeff 0 = 0 := by
    by_contra hc
    have := hL hc
    simp at this
  have heq := eq_C_add_sum_X_of_totalDegree_le_one hL.totalDegree_le
  rw [hL0, map_zero, zero_add] at heq
  refine ⟨L.coeff (Finsupp.single 0 1), L.coeff (Finsupp.single 1 1), ?_⟩
  have hLZ : liftZ F (evalXY0 F L) =
      ∑ j : Fin 5, MvPolynomial.C (L.coeff (Finsupp.single (![2, 3, 4, 5, 6] j) 1)) *
        MvPolynomial.X (![2, 3, 4, 5, 6] j) := by
    conv_lhs => rw [heq]
    simp only [Fin.sum_univ_seven, Fin.sum_univ_five]
    simp [evalXY0, liftZ, ← MvPolynomial.algebraMap_eq]
  rw [hLZ]
  have h02 : (![2, 3, 4, 5, 6] 0 : Fin 7) = 2 := rfl
  have h13 : (![2, 3, 4, 5, 6] 1 : Fin 7) = 3 := rfl
  have h24 : (![2, 3, 4, 5, 6] 2 : Fin 7) = 4 := rfl
  have h35 : (![2, 3, 4, 5, 6] 3 : Fin 7) = 5 := rfl
  have h46 : (![2, 3, 4, 5, 6] 4 : Fin 7) = 6 := rfl
  conv_lhs => rw [heq]
  simp only [Fin.sum_univ_seven, Fin.sum_univ_five, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    h02, h13, h24, h35, h46]
  ring

private lemma weightedHomogeneousComponent_eq_zero_of_totalDegree_le_two {F : Type*} [CommRing F]
    {D : ℕ} (hD5 : 5 ≤ D) {p : MvPolynomial (Fin 7) F} (hp : p.totalDegree ≤ 2) :
    MvPolynomial.weightedHomogeneousComponent orbit3aWeight D p = 0 := by
  apply MvPolynomial.weightedHomogeneousComponent_eq_zero'
  intro d hd
  have hw_le : Finsupp.weight orbit3aWeight d ≤ 2 * ∑ i ∈ d.support, d i := by
    change (∑ i ∈ d.support, d i • orbit3aWeight i) ≤ 2 * ∑ i ∈ d.support, d i
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : orbit3aWeight i ≤ 2 := by fin_cases i <;> decide
    simpa [smul_eq_mul, mul_comm] using Nat.mul_le_mul_left (d i) hi
  have htd : ∑ i ∈ d.support, d i ≤ p.totalDegree := by
    change (d.sum fun _ e => e) ≤ p.totalDegree
    exact Finset.le_sup (f := fun s : Fin 7 →₀ ℕ => s.sum fun _ e => e) hd
  omega

private lemma eq_sum_weightedHomogeneousComponent_of_le {F V : Type*} [CommRing F]
    (w : V → ℕ) {n : ℕ} {f : MvPolynomial V F}
    (hf : ∀ d ∈ f.support, Finsupp.weight w d ≤ n) :
    ∑ a ∈ Finset.range (n + 1), MvPolynomial.weightedHomogeneousComponent w a f = f := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single (Finsupp.weight w d)]
    · rw [ite_eq_left rfl]
    · intro b _ hne; exact ite_eq_right hne.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf d hd))) hnot
  · have h0 : f.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [h0]

private lemma weightedHomogeneousComponent_mul_top {F V : Type*} [CommRing F]
    (w : V → ℕ) {m n : ℕ} {f g : MvPolynomial V F}
    (hf : ∀ d ∈ f.support, Finsupp.weight w d ≤ m)
    (hg : ∀ d ∈ g.support, Finsupp.weight w d ≤ n) :
    (∀ d ∈ (f * g).support, Finsupp.weight w d ≤ m + n) ∧
      MvPolynomial.weightedHomogeneousComponent w (m + n) (f * g) =
        MvPolynomial.weightedHomogeneousComponent w m f *
          MvPolynomial.weightedHomogeneousComponent w n g := by
  classical
  have hwh_mem : ∀ (k : ℕ) (p : MvPolynomial V F),
      (MvPolynomial.weightedHomogeneousComponent w k p).IsWeightedHomogeneous w k := fun k p => by
    have hm := MvPolynomial.weightedHomogeneousComponent_mem w p k
    rwa [MvPolynomial.mem_weightedHomogeneousSubmodule] at hm
  constructor
  · intro d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hd)
    rw [map_add]
    exact Nat.add_le_add (hf d₁ hd₁) (hg d₂ hd₂)
  · conv_lhs =>
      arg 2
      rw [← eq_sum_weightedHomogeneousComponent_of_le w hf,
        ← eq_sum_weightedHomogeneousComponent_of_le w hg, Finset.sum_mul]
    rw [map_sum, Finset.sum_eq_single m]
    · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single n]
      · exact MvPolynomial.weightedHomogeneousComponent_eq_self ((hwh_mem m f).mul (hwh_mem n g))
      · intro b hb hbn
        have hnb : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [MvPolynomial.weightedHomogeneousComponent_of_mem ((hwh_mem m f).mul (hwh_mem b g))]
        exact ite_eq_right (by omega)
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    · intro a ha ham
      have hna : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hnb : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [MvPolynomial.weightedHomogeneousComponent_of_mem ((hwh_mem a f).mul (hwh_mem b g))]
      exact ite_eq_right (by omega)
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

private lemma weightedHomogeneousComponent_list_prod {F V : Type*} [CommRing F] [DecidableEq V]
    (w : V → ℕ) (gs : List (ℕ × MvPolynomial V F))
    (hgs : ∀ p ∈ gs, ∀ d ∈ p.2.support, Finsupp.weight w d ≤ p.1) :
    (∀ d ∈ (gs.map Prod.snd).prod.support, Finsupp.weight w d ≤ (gs.map Prod.fst).sum) ∧
      MvPolynomial.weightedHomogeneousComponent w (gs.map Prod.fst).sum (gs.map Prod.snd).prod =
        (gs.map (fun p => MvPolynomial.weightedHomogeneousComponent w p.1 p.2)).prod := by
  induction gs with
  | nil =>
    refine ⟨fun d hd => ?_, ?_⟩
    · have hd0 : d = 0 := by
        by_contra h0
        have h1c : (1 : MvPolynomial V F).coeff d = 0 := by
          rw [MvPolynomial.coeff_one]; exact ite_eq_right fun h => h0 h.symm
        exact (MvPolynomial.mem_support_iff.mp hd) h1c
      simp [hd0]
    · simp [MvPolynomial.weightedHomogeneousComponent_eq_self (MvPolynomial.isWeightedHomogeneous_one F w)]
  | cons p gs ih =>
    obtain ⟨ih_sup, ih_prod⟩ := ih (fun q hq => hgs q (List.mem_cons_of_mem p hq))
    have hmul := weightedHomogeneousComponent_mul_top w (hgs p List.mem_cons_self) ih_sup
    refine ⟨by simpa using hmul.1, ?_⟩
    simpa [ih_prod] using hmul.2

private lemma list_X_add_C_prod_roots {R : Type*} [CommRing R] [IsDomain R]
    {L₁ L₂ : List R}
    (heq : (L₁.map (fun a => Polynomial.X + Polynomial.C a)).prod =
      (L₂.map (fun a => Polynomial.X + Polynomial.C a)).prod) :
    List.Perm L₁ L₂ := by
  have hroots : ∀ (L : List R),
      ((L.map (fun a => Polynomial.X + Polynomial.C a)).prod).Monic ∧
      ((L.map (fun a => Polynomial.X + Polynomial.C a)).prod).roots = Multiset.ofList (L.map (- ·)) := by
    intro L
    induction L with
    | nil => simp [Polynomial.monic_one]
    | cons a L ih =>
      have ha : (Polynomial.X + Polynomial.C a).Monic := Polynomial.monic_X_add_C a
      refine ⟨ha.mul ih.1, ?_⟩
      rw [List.map_cons, List.prod_cons, Polynomial.roots_mul (ha.mul ih.1).ne_zero,
        show Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) by rw [map_neg, sub_neg_eq_add],
        Polynomial.roots_X_sub_C, ih.2]
      simp
  have hr : Multiset.ofList (L₁.map (- ·)) = Multiset.ofList (L₂.map (- ·)) := by
    rw [← (hroots L₁).2, ← (hroots L₂).2, heq]
  have hperm_neg : List.Perm (L₁.map (- ·)) (L₂.map (- ·)) := Multiset.coe_eq_coe.mp hr
  simpa [Function.comp_def, neg_neg] using hperm_neg.map (- ·)

private lemma xy_add_L_add_C_weight2 {F : Type*} [CommRing F]
    {L : MvPolynomial (Fin 7) F} (hL : L.IsHomogeneous 1) (d : F) :
    (∀ e ∈ (MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d).support,
      Finsupp.weight orbit3aWeight e ≤ 2) ∧
    MvPolynomial.weightedHomogeneousComponent orbit3aWeight 2
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d) =
        MvPolynomial.X 0 * MvPolynomial.X 1 + liftZ F (evalXY0 F L) := by
  classical
  have hxy_w : MvPolynomial.IsWeightedHomogeneous orbit3aWeight
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 7) F) 2 :=
    (MvPolynomial.isWeightedHomogeneous_X F orbit3aWeight 0).mul
      (MvPolynomial.isWeightedHomogeneous_X F orbit3aWeight 1)
  have hZ_w : (liftZ F (evalXY0 F L)).IsWeightedHomogeneous orbit3aWeight 2 :=
    liftZ_isHomogeneous_one_weight2 (evalXY0_isHomogeneous hL)
  constructor
  · intro e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h12 | h0
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h2 | h1
      · exact le_of_eq (hxy_w (MvPolynomial.mem_support_iff.mp h2))
      · have hdeg : (e.sum fun _ c => c) = 1 := by simpa [Finsupp.weight_apply] using hL (MvPolynomial.mem_support_iff.mp h1)
        have hw_le : Finsupp.weight orbit3aWeight e ≤ 2 * ∑ i ∈ e.support, e i := by
          change (∑ i ∈ e.support, e i • orbit3aWeight i) ≤ 2 * ∑ i ∈ e.support, e i
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : orbit3aWeight i ≤ 2 := by fin_cases i <;> decide
          simpa [smul_eq_mul, mul_comm] using Nat.mul_le_mul_left (e i) hi
        have hsum : ∑ i ∈ e.support, e i = 1 := hdeg
        omega
    · have he0 : e = 0 := by
        by_contra hc
        exact (MvPolynomial.mem_support_iff.mp h0) (by simp [MvPolynomial.coeff_C, Ne.symm hc])
      simp [he0]
  · obtain ⟨c₀, c₁, hL_split⟩ := isHomogeneous_one_split_xy hL
    have hx0 : MvPolynomial.weightedHomogeneousComponent orbit3aWeight 2 (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) = 0 :=
      (MvPolynomial.isWeightedHomogeneous_X F orbit3aWeight 0).weightedHomogeneousComponent_ne 2 (by decide)
    have hx1 : MvPolynomial.weightedHomogeneousComponent orbit3aWeight 2 (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) = 0 :=
      (MvPolynomial.isWeightedHomogeneous_X F orbit3aWeight 1).weightedHomogeneousComponent_ne 2 (by decide)
    have hd : MvPolynomial.weightedHomogeneousComponent orbit3aWeight 2 (MvPolynomial.C d : MvPolynomial (Fin 7) F) = 0 :=
      (MvPolynomial.isWeightedHomogeneous_C orbit3aWeight d).weightedHomogeneousComponent_ne 2 (by decide)
    rw [map_add, map_add, MvPolynomial.weightedHomogeneousComponent_eq_self hxy_w, hd, add_zero]
    conv_lhs => rw [hL_split]
    simp only [map_add, map_smul, hx0, hx1, smul_zero, zero_add,
      MvPolynomial.weightedHomogeneousComponent_eq_self hZ_w]

private lemma d5_m_other_0_weighted {F : Type*} [Field F] {D s : ℕ}
    (hD5 : 5 ≤ D) (_hs1 : 1 ≤ s) (hsD : 2 * s ≤ D)
    {r : Fin 5 → F} {i_top : Fin 5} (hr_top : r i_top = 1)
    {P : Fin 5 → MvPolynomial (Fin 7) F}
    {c_top : F} (hc_top : c_top ≠ 0)
    {u_ex : MvPolynomial (Fin 7) F} (hu_ex : u_ex = MvPolynomial.X 0 ∨ u_ex = MvPolynomial.X 1)
    {pairs : Fin 5 → List (MvPolynomial (Fin 7) F × F)} {ex : Fin 5 → List F}
    (hpairs_len : ∀ k, r k ≠ 0 → (pairs k).length = s)
    (hex_len : ∀ k, r k ≠ 0 → (ex k).length = D - 2 * s)
    (hpairs_hom : ∀ k, r k ≠ 0 → ∀ pr ∈ pairs k, pr.1.IsHomogeneous 1)
    (hP_fac : ∀ k, r k ≠ 0 → P k = MvPolynomial.C c_top *
      ((pairs k).map (fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2)).prod *
      ((ex k).map (fun α => u_ex + MvPolynomial.C α)).prod)
    (hP_diff : ∀ k, r k ≠ 0 → (P k - P i_top).totalDegree ≤ 2)
    (hT2_mem : ∃ α₂ : F, orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧
        x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) }) :
    False := by
  classical
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  have hu_w : u_ex.IsWeightedHomogeneous orbit3aWeight 1 := by
    rcases hu_ex with rfl | rfl <;> exact MvPolynomial.isWeightedHomogeneous_X F orbit3aWeight _
  have hu_ne : u_ex ≠ 0 := by rcases hu_ex with rfl | rfl <;> exact MvPolynomial.X_ne_zero _
  have hu_eval : evalXY0 F u_ex = 0 := by
    rcases hu_ex with rfl | rfl <;> simp [evalXY0]
  have hC_sup : ∀ (c : F) (e : Fin 7 →₀ ℕ),
      e ∈ (MvPolynomial.C c : MvPolynomial (Fin 7) F).support → e = 0 := fun c e he => by
    by_contra h0
    exact (MvPolynomial.mem_support_iff.mp he) (by simp [MvPolynomial.coeff_C, Ne.symm h0])
  have hwh_Pk : ∀ k, r k ≠ 0 →
      MvPolynomial.weightedHomogeneousComponent orbit3aWeight D (P k) =
        MvPolynomial.C c_top *
          ((pairs k).map (fun pr => xy + liftZ F (evalXY0 F pr.1))).prod * u_ex ^ (D - 2 * s) := by
    intro k hrk
    let fac_pair : (MvPolynomial (Fin 7) F × F) → ℕ × MvPolynomial (Fin 7) F :=
      fun pr => (2, xy + pr.1 + MvPolynomial.C pr.2)
    let fac_ex : F → ℕ × MvPolynomial (Fin 7) F := fun α => (1, u_ex + MvPolynomial.C α)
    let gs : List (ℕ × MvPolynomial (Fin 7) F) :=
      [(0, MvPolynomial.C c_top)] ++ (pairs k).map fac_pair ++ (ex k).map fac_ex
    have hsum2 : ∀ l : List (MvPolynomial (Fin 7) F × F), (l.map fun _ => (2 : ℕ)).sum = l.length * 2 :=
      fun l => by induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    have hsum1 : ∀ l : List F, (l.map fun _ => (1 : ℕ)).sum = l.length * 1 :=
      fun l => by induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    have hgs_len : (gs.map Prod.fst).sum = D := by
      simp only [gs, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.map_map, Function.comp_def, fac_pair, fac_ex]
      rw [hsum2 (pairs k), hsum1 (ex k), hpairs_len k hrk, hex_len k hrk]
      omega
    have hgs_prod : (gs.map Prod.snd).prod = P k := by
      rw [hP_fac k hrk]
      simp only [gs, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.map_map, Function.comp_def,
        fac_pair, fac_ex, xy]
    have hgs_sup : ∀ g ∈ gs, ∀ d ∈ g.2.support, Finsupp.weight orbit3aWeight d ≤ g.1 := by
      intro g hg d hd
      simp only [gs, List.mem_append, List.mem_singleton, List.mem_map] at hg
      rcases hg with (rfl | ⟨pr, hpr, rfl⟩) | ⟨α, _, rfl⟩
      · rw [hC_sup c_top d hd]; simp
      · exact (xy_add_L_add_C_weight2 (hpairs_hom k hrk pr hpr) pr.2).1 d hd
      · rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hu | hc
        · exact le_of_eq (hu_w (MvPolynomial.mem_support_iff.mp hu))
        · rw [hC_sup α d hc]; simp
    have hlist := (weightedHomogeneousComponent_list_prod orbit3aWeight gs hgs_sup).2
    rw [hgs_len, hgs_prod] at hlist
    rw [hlist]
    simp only [gs, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_map, Function.comp_def, fac_pair, fac_ex]
    have hc_wh : MvPolynomial.weightedHomogeneousComponent orbit3aWeight 0 (MvPolynomial.C c_top) = MvPolynomial.C c_top :=
      MvPolynomial.weightedHomogeneousComponent_eq_self (MvPolynomial.isWeightedHomogeneous_C _ _)
    have hp_wh : ∀ pr ∈ pairs k,
        MvPolynomial.weightedHomogeneousComponent orbit3aWeight 2 (xy + pr.1 + MvPolynomial.C pr.2) =
          xy + liftZ F (evalXY0 F pr.1) := fun pr hpr =>
      (xy_add_L_add_C_weight2 (hpairs_hom k hrk pr hpr) pr.2).2
    have hex_wh : ∀ α, MvPolynomial.weightedHomogeneousComponent orbit3aWeight 1 (u_ex + MvPolynomial.C α) = u_ex :=
      fun α => by
        have hc0 : MvPolynomial.weightedHomogeneousComponent orbit3aWeight 1
            (MvPolynomial.C α : MvPolynomial (Fin 7) F) = 0 :=
          (MvPolynomial.weightedHomogeneousComponent_of_mem
            (MvPolynomial.isWeightedHomogeneous_C orbit3aWeight α)).trans (ite_eq_right (by decide))
        rw [map_add, MvPolynomial.weightedHomogeneousComponent_eq_self hu_w, hc0, add_zero]
    have hrep : (ex k).map (fun x =>
        MvPolynomial.weightedHomogeneousComponent orbit3aWeight 1 (u_ex + MvPolynomial.C x)) =
        List.replicate (ex k).length u_ex := by
      induction ex k with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, hex_wh, ih, List.length_cons, List.replicate_succ]
    rw [hc_wh, List.map_congr_left hp_wh, hrep, List.prod_replicate, hex_len k hrk]
  have hperm_k : ∀ k, r k ≠ 0 →
      List.Perm ((pairs k).map fun pr => evalXY0 F pr.1) ((pairs i_top).map fun pr => evalXY0 F pr.1) := by
    intro k hrk
    have hdiff_wh : MvPolynomial.weightedHomogeneousComponent orbit3aWeight D (P k - P i_top) = 0 :=
      weightedHomogeneousComponent_eq_zero_of_totalDegree_le_two hD5 (hP_diff k hrk)
    rw [map_sub, hwh_Pk k hrk, hwh_Pk i_top hr_itop_ne, sub_eq_zero] at hdiff_wh
    have hprod_eq : ((pairs k).map (fun pr => xy + liftZ F (evalXY0 F pr.1))).prod =
        ((pairs i_top).map (fun pr => xy + liftZ F (evalXY0 F pr.1))).prod := by
      have h1 := mul_right_cancel₀ (pow_ne_zero (D - 2 * s) hu_ne) hdiff_wh
      exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hc_top) h1
    let φ : MvPolynomial (Fin 7) F →+* Polynomial (MvPolynomial (Fin 5) F) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun i : Fin 7 =>
        match i.val with
        | 0 => Polynomial.X
        | 1 => 1
        | 2 => Polynomial.C (MvPolynomial.X 0)
        | 3 => Polynomial.C (MvPolynomial.X 1)
        | 4 => Polynomial.C (MvPolynomial.X 2)
        | 5 => Polynomial.C (MvPolynomial.X 3)
        | _ => Polynomial.C (MvPolynomial.X 4)
    have hφ_xy : φ xy = Polynomial.X := by simp [φ, xy]
    have hφ_liftZ : ∀ q : MvPolynomial (Fin 5) F, φ (liftZ F q) = Polynomial.C q := by
      have hc : φ.comp (liftZ F).toRingHom = Polynomial.C :=
        MvPolynomial.ringHom_ext (fun r => by simp [φ])
          (fun j => by fin_cases j <;> simp [φ, liftZ])
      intro q; exact congrArg (fun f : MvPolynomial (Fin 5) F →+* _ => f q) hc
    have hφ_eq := congrArg φ hprod_eq
    simp only [map_list_prod, List.map_map, Function.comp_def, map_add, hφ_xy, hφ_liftZ] at hφ_eq
    have hφ_eq' : (((pairs k).map fun pr => evalXY0 F pr.1).map fun a => Polynomial.X + Polynomial.C a).prod =
        (((pairs i_top).map fun pr => evalXY0 F pr.1).map fun a => Polynomial.X + Polynomial.C a).prod := by
      rw [List.map_map, List.map_map]
      exact hφ_eq
    exact list_X_add_C_prod_roots hφ_eq'
  let Lbar₀_nz : List (MvPolynomial (Fin 5) F) :=
    ((pairs i_top).map (fun pr => evalXY0 F pr.1)).filter (fun ℓ => decide (ℓ ≠ 0))
  let N : ℕ := Lbar₀_nz.length
  have hLbar₀_mem : ∀ ℓ ∈ Lbar₀_nz, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 := by
    intro ℓ hℓ
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp hℓ
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hmem
    exact ⟨evalXY0_isHomogeneous (hpairs_hom i_top hr_itop_ne pr hpr), of_decide_eq_true hne⟩
  have hPk_evalXY0 : ∀ k, r k ≠ 0 → ∃ (C_k : F) (nz : List (MvPolynomial (Fin 5) F)),
      nz.length = N ∧
      (∀ u ∈ nz, u.totalDegree = 1) ∧
      List.Perm (nz.map (MvPolynomial.homogeneousComponent 1)) Lbar₀_nz ∧
      evalXY0 F (P k) = MvPolynomial.C C_k * nz.prod := by
    intro k hrk
    let p_nz := (pairs k).filter (fun pr => decide (evalXY0 F pr.1 ≠ 0))
    let p_z := (pairs k).filter (fun pr => !(decide (evalXY0 F pr.1 ≠ 0)))
    have hperm_part := list_perm_filter_not (fun pr : MvPolynomial (Fin 7) F × F => decide (evalXY0 F pr.1 ≠ 0)) (pairs k)
    have hprod_split : ((pairs k).map (fun pr => evalXY0 F pr.1 + MvPolynomial.C pr.2)).prod =
        (p_nz.map (fun pr => evalXY0 F pr.1 + MvPolynomial.C pr.2)).prod *
          MvPolynomial.C ((p_z.map Prod.snd).prod) := by
      rw [hperm_part.map _ |>.prod_eq, List.map_append, List.prod_append]
      congr 1
      have hzp : (p_z.map (fun pr => evalXY0 F pr.1 + MvPolynomial.C pr.2)) =
          (p_z.map Prod.snd).map MvPolynomial.C := by
        rw [List.map_map]
        refine List.map_congr_left fun pr hpr => ?_
        have h0 : evalXY0 F pr.1 = 0 := by
          have := (List.mem_filter.mp hpr).2
          simpa using this
        simp [h0]
      rw [hzp, ← map_list_prod]
    let C_k : F := c_top * (p_z.map Prod.snd).prod * (ex k).prod
    let nz : List (MvPolynomial (Fin 5) F) := p_nz.map (fun pr => evalXY0 F pr.1 + MvPolynomial.C pr.2)
    have hperm_nz : List.Perm (nz.map (MvPolynomial.homogeneousComponent 1)) Lbar₀_nz := by
      have hmap1 : nz.map (MvPolynomial.homogeneousComponent 1) =
          p_nz.map (fun pr => evalXY0 F pr.1) := by
        rw [List.map_map]
        refine List.map_congr_left fun pr hpr => ?_
        have hhom1 := evalXY0_isHomogeneous (hpairs_hom k hrk pr (List.mem_filter.mp hpr).1)
        simp only [Function.comp_def, map_add, MvPolynomial.homogeneousComponent_eq_self hhom1,
          (MvPolynomial.homogeneousComponent_of_mem (m := 1) (n := 0) (MvPolynomial.isHomogeneous_C _ _)).trans
            (ite_eq_right (by decide)), add_zero]
      rw [hmap1]
      have hf := (hperm_k k hrk).filter (fun ℓ : MvPolynomial (Fin 5) F => decide (ℓ ≠ 0))
      rwa [List.filter_map] at hf
    refine ⟨C_k, nz, ?_, ?_, hperm_nz, ?_⟩
    · rw [← List.length_map (MvPolynomial.homogeneousComponent 1), hperm_nz.length_eq]
    · intro u hu
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hu
      have hne : evalXY0 F pr.1 ≠ 0 := by simpa using (List.mem_filter.mp hpr).2
      have hhom1 := evalXY0_isHomogeneous (hpairs_hom k hrk pr (List.mem_filter.mp hpr).1)
      rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
        (by rw [MvPolynomial.totalDegree_C, hhom1.totalDegree hne]; omega), hhom1.totalDegree hne]
    · have hev_C : ∀ c : F, evalXY0 F (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      rw [hP_fac k hrk, map_mul, map_mul, hev_C]
      have hp1 : evalXY0 F ((pairs k).map (fun pr => xy + pr.1 + MvPolynomial.C pr.2)).prod =
          (p_nz.map (fun pr => evalXY0 F pr.1 + MvPolynomial.C pr.2)).prod *
            MvPolynomial.C ((p_z.map Prod.snd).prod) := by
        rw [← hprod_split, map_list_prod, List.map_map]
        congr 1; refine List.map_congr_left fun pr _ => ?_
        simp [xy, evalXY0_X_0, hev_C]
      have hp2 : evalXY0 F ((ex k).map (fun α => u_ex + MvPolynomial.C α)).prod =
          MvPolynomial.C ((ex k).prod) := by
        rw [map_list_prod, List.map_map]
        have hcon : (ex k).map (⇑(evalXY0 F) ∘ fun α => u_ex + MvPolynomial.C α) = (ex k).map MvPolynomial.C :=
          List.map_congr_left fun α _ => by simp [hu_eval, hev_C]
        rw [hcon, ← map_list_prod]
      rw [hp1, hp2]
      dsimp only [C_k, nz]; rw [map_mul, map_mul]; ring
  let S_L : Submodule F (MvPolynomial (Fin 5) F) := Submodule.span F { ℓ | ℓ ∈ Lbar₀_nz }
  have hS_L_hom : ∀ m ∈ S_L, m.IsHomogeneous 1 :=
    fun m hm => isHomogeneous_mem_span_of_forall (fun ℓ hℓ => (hLbar₀_mem ℓ hℓ).1) hm
  have hkill_of_dim3 : Module.finrank F S_L ≤ 3 → False := by
    intro hdim3
    have : Module.Finite F S_L := Module.Finite.span_of_finite F Lbar₀_nz.finite_toSet
    obtain ⟨b, hb_hom, hS_le⟩ := span_three_of_finrank_le_three S_L hS_L_hom hdim3
    obtain ⟨α₂, hT2⟩ := hT2_mem
    have hT2_eval : evalXY0 F (orbit3aCoordFun F 2) ∈
        Submodule.span F (Set.range fun p : Fin 3 × Fin 3 => b p.1 * b p.2) := by
      have h1 := Submodule.mem_map_of_mem (f := (evalXY0 F).toLinearMap) hT2
      dsimp only [AlgHom.toLinearMap_apply] at h1
      rw [map_sub, map_smul, show evalXY0 F (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 by
        simp [evalXY0_X_0], smul_zero, sub_zero, Submodule.map_span] at h1
      refine Submodule.span_le.mpr ?_ h1
      rintro _ ⟨_, ⟨k, hrk, rfl⟩, rfl⟩
      obtain ⟨C_k, nz_k, _, hnz_deg, hperm_k, hev_k⟩ := hPk_evalXY0 k hrk
      obtain ⟨C₀, nz₀, _, hnz₀_deg, hperm₀, hev₀⟩ := hPk_evalXY0 i_top hr_itop_ne
      have hnz_S : ∀ L ∈ [nz_k, nz₀], ∀ (hperm : List.Perm (L.map (MvPolynomial.homogeneousComponent 1)) Lbar₀_nz)
          u, u ∈ L → MvPolynomial.homogeneousComponent 1 u ∈ S_L := by
        intro L _ hperm u hu
        exact Submodule.subset_span (hperm.subset (List.mem_map_of_mem hu))
      have hk_mem := (list_prod_affine_homogeneousComponent_two S_L nz_k (fun u hu => le_of_eq (hnz_deg u hu))
        (hnz_S nz_k (by simp) hperm_k)).2.2
      have h0_mem := (list_prod_affine_homogeneousComponent_two S_L nz₀ (fun u hu => le_of_eq (hnz₀_deg u hu))
        (hnz_S nz₀ (by simp) hperm₀)).2.2
      change evalXY0 F (MvPolynomial.homogeneousComponent 2 (P k - P i_top)) ∈ _
      rw [evalXY0_homogeneousComponent, map_sub, hev_k, hev₀,
        ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, ← Algebra.smul_def,
        map_sub, map_smul, map_smul]
      have hinj : ∀ {m₁ m₂ : MvPolynomial (Fin 5) F}, m₁ ∈ S_L → m₂ ∈ S_L →
          m₁ * m₂ ∈ Submodule.span F (Set.range fun p : Fin 3 × Fin 3 => b p.1 * b p.2) := by
        intro m₁ m₂ hm₁ hm₂
        have h1s := hS_le hm₁
        have h2s := hS_le hm₂
        rw [Submodule.mem_span_range_iff_exists_fun] at h1s h2s
        obtain ⟨c₁, hc₁⟩ := h1s; obtain ⟨c₂, hc₂⟩ := h2s
        rw [← hc₁, ← hc₂, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [Finset.mul_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [smul_mul_assoc, mul_smul_comm]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩))
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.span_le.mpr ?_ hk_mem))
        (Submodule.smul_mem _ _ (Submodule.span_le.mpr ?_ h0_mem))
      · rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact hinj hm₁ hm₂
      · rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact hinj hm₁ hm₂
    refine orbit3a_evalXY0_T2_not_in_span3 b (fun a => hb_hom a) ?_
    refine Submodule.span_le.mpr ?_ hT2_eval
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.subset_span (Or.inr ⟨b i, Submodule.subset_span ⟨i, rfl⟩,
      b j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩)
  by_cases hN3 : N ≤ 3
  · have hsub : S_L = Submodule.span F (Lbar₀_nz.toFinset : Set (MvPolynomial (Fin 5) F)) :=
      congrArg (Submodule.span F) (by ext; simp)
    have hrank : Module.finrank F S_L ≤ 3 := calc
      Module.finrank F S_L = Module.finrank F (Submodule.span F (Lbar₀_nz.toFinset : Set (MvPolynomial (Fin 5) F))) :=
        congrArg (fun S : Submodule F (MvPolynomial (Fin 5) F) => Module.finrank F S) hsub
      _ ≤ Lbar₀_nz.toFinset.card := finrank_span_finset_le_card Lbar₀_nz.toFinset
      _ ≤ N := (List.toFinset_card_le Lbar₀_nz)
      _ ≤ 3 := hN3
    exact hkill_of_dim3 hrank
  · have hN4 : 4 ≤ N := by omega
    by_cases hdim4 : 4 ≤ Module.finrank F S_L
    · by_cases hAll0 : ∀ k, r k ≠ 0 → (evalXY0 F (P k)) = 0
      · obtain ⟨α₂, hT2⟩ := hT2_mem
        have h0_eval : evalXY0 F (orbit3aCoordFun F 2) = 0 := by
          have h1 := Submodule.mem_map_of_mem (f := (evalXY0 F).toLinearMap) hT2
          dsimp only [AlgHom.toLinearMap_apply] at h1
          rw [map_sub, map_smul, show evalXY0 F (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 by
            simp [evalXY0_X_0], smul_zero, sub_zero] at h1
          have hbot : Submodule.map (evalXY0 F).toLinearMap (Submodule.span F
              { x | ∃ k, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) }) = ⊥ := by
            rw [Submodule.map_span, Submodule.span_eq_bot]
            rintro _ ⟨_, ⟨k, hrk, rfl⟩, rfl⟩
            change evalXY0 F (MvPolynomial.homogeneousComponent 2 (P k - P i_top)) = 0
            rw [evalXY0_homogeneousComponent, map_sub, hAll0 k hrk, hAll0 i_top hr_itop_ne, sub_self, map_zero]
          rw [hbot, Submodule.mem_bot] at h1; exact h1
        exact orbit3a_evalXY0_T2_ne_zero h0_eval
      · push Not at hAll0
        obtain ⟨k₀, hrk₀, hk₀_ne⟩ := hAll0
        obtain ⟨C₀, nz₀, hlen₀, hdeg₀, hperm₀, hev₀⟩ := hPk_evalXY0 k₀ hrk₀
        have hC₀_ne : C₀ ≠ 0 := fun hc => hk₀_ne (by rw [hev₀, hc, map_zero, zero_mul])
        have heval_eq : ∀ k, r k ≠ 0 → evalXY0 F (P k) = evalXY0 F (P k₀) := by
          intro k hrk
          obtain ⟨C_k, nz_k, hlen_k, hdeg_k, hperm_k, hev_k⟩ := hPk_evalXY0 k hrk
          have hdeg_diff : (evalXY0 F (P k) - evalXY0 F (P k₀)).totalDegree ≤ 2 := by
            rw [← map_sub]
            exact (evalXY0_totalDegree_le _).trans (le_trans (by
              rw [show P k - P k₀ = (P k - P i_top) - (P k₀ - P i_top) by ring]
              exact MvPolynomial.totalDegree_sub _ _) (max_le (hP_diff k hrk) (hP_diff k₀ hrk₀)))
          have htop_eq : MvPolynomial.homogeneousComponent N (evalXY0 F (P k)) =
              MvPolynomial.homogeneousComponent N (evalXY0 F (P k₀)) := by
            rw [← sub_eq_zero, ← map_sub]
            exact MvPolynomial.homogeneousComponent_eq_zero N _ (by omega)
          have hnz_top : ∀ L : List (MvPolynomial (Fin 5) F), (∀ u ∈ L, u.totalDegree = 1) →
              ∀ (c : F), MvPolynomial.homogeneousComponent L.length (MvPolynomial.C c * L.prod) =
                MvPolynomial.C c * (L.map (MvPolynomial.homogeneousComponent 1)).prod := fun L hL c => by
            by_cases hc0 : c = 0
            · simp [hc0]
            · exact (affine_list_top hc0 hL).2
          have hprod_nz_eq : (nz_k.map (MvPolynomial.homogeneousComponent 1)).prod = Lbar₀_nz.prod :=
            hperm_k.prod_eq
          have hprod_nz₀_eq : (nz₀.map (MvPolynomial.homogeneousComponent 1)).prod = Lbar₀_nz.prod :=
            hperm₀.prod_eq
          have hLbar₀_prod_ne : Lbar₀_nz.prod ≠ 0 :=
            List.prod_ne_zero fun h0 => (hLbar₀_mem 0 h0).2 rfl
          have hC_eq : C_k = C₀ := by
            have h1 := htop_eq
            rw [hev_k, hev₀, ← hlen_k, hnz_top nz_k hdeg_k C_k, hlen_k, ← hlen₀,
              hnz_top nz₀ hdeg₀ C₀, hprod_nz_eq, hprod_nz₀_eq] at h1
            have hC_sub : MvPolynomial.C (C_k - C₀) * Lbar₀_nz.prod = 0 := by
              rw [map_sub, sub_mul, sub_eq_zero]; exact h1
            exact sub_eq_zero.mp (by
              simpa using congrArg (MvPolynomial.eval 0) ((mul_eq_zero.mp hC_sub).resolve_right hLbar₀_prod_ne))
          have hS_span_eq : Submodule.span F { ℓ | ℓ ∈ nz₀.map (MvPolynomial.homogeneousComponent 1) } = S_L := by
            congr 1; ext x; exact hperm₀.mem_iff
          exact affine_prod_eq_of_diff_le_two hC₀_ne (hC_eq ▸ hC₀_ne) hdeg₀ hdeg_k hev₀ hev_k
            (by rw [hlen₀]; omega) (by rw [hlen₀]; exact htop_eq) hdeg_diff (by rw [hS_span_eq]; exact hdim4)
        obtain ⟨α₂, hT2⟩ := hT2_mem
        have h0_eval : evalXY0 F (orbit3aCoordFun F 2) = 0 := by
          have h1 := Submodule.mem_map_of_mem (f := (evalXY0 F).toLinearMap) hT2
          dsimp only [AlgHom.toLinearMap_apply] at h1
          rw [map_sub, map_smul, show evalXY0 F (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 by
            simp [evalXY0_X_0], smul_zero, sub_zero] at h1
          have hbot : Submodule.map (evalXY0 F).toLinearMap (Submodule.span F
              { x | ∃ k, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) }) = ⊥ := by
            rw [Submodule.map_span, Submodule.span_eq_bot]
            rintro _ ⟨_, ⟨k, hrk, rfl⟩, rfl⟩
            change evalXY0 F (MvPolynomial.homogeneousComponent 2 (P k - P i_top)) = 0
            rw [evalXY0_homogeneousComponent, map_sub, heval_eq k hrk, heval_eq i_top hr_itop_ne, sub_self, map_zero]
          rw [hbot, Submodule.mem_bot] at h1; exact h1
        exact orbit3a_evalXY0_T2_ne_zero h0_eval
    · exact hkill_of_dim3 (by omega)

private lemma d5_m_other_1_diff {F : Type*} [Field F] {D : ℕ} (hD5 : 5 ≤ D)
    {l₀ : MvPolynomial (Fin 7) F} (hl₀ : l₀.IsHomogeneous 1) (hl₀0 : l₀ ≠ 0)
    {P_k P₀ R_k R₀ : MvPolynomial (Fin 7) F} {a_k a₀ : F}
    (hPk : P_k = (l₀ + MvPolynomial.C a_k) * R_k) (hP₀ : P₀ = (l₀ + MvPolynomial.C a₀) * R₀)
    (hRk_deg : R_k.totalDegree ≤ D - 1) (hR₀_deg : R₀.totalDegree ≤ D - 1)
    (hRtop : MvPolynomial.homogeneousComponent (D - 1) R_k = MvPolynomial.homogeneousComponent (D - 1) R₀)
    (hndvd : ¬ l₀ ∣ MvPolynomial.homogeneousComponent (D - 1) R₀)
    (hdiff : (P_k - P₀).totalDegree ≤ 2) :
    ∃ M : MvPolynomial (Fin 7) F, M.IsHomogeneous 1 ∧
      MvPolynomial.homogeneousComponent 2 (P_k - P₀) = M * l₀ := by
  have ha_eq : l₀ + MvPolynomial.C a_k = l₀ + MvPolynomial.C a₀ := by
    have h := direct_psi_factor_uniqueness (P₁ := P_k) (P₂ := P₀) (m₀ := 1) (D := D)
      (a₁ := fun _ => a_k) (a₂ := fun _ => a₀) hl₀ hl₀0 hdiff (by omega)
      (by simpa using hPk) (by simpa using hP₀) hRk_deg hR₀_deg hRtop (hRtop ▸ hndvd)
    simpa using h
  have hP_sub : P_k - P₀ = (l₀ + MvPolynomial.C a₀) * (R_k - R₀) := by
    rw [hPk, hP₀, ha_eq]; ring
  have hl_deg : (l₀ + MvPolynomial.C a₀).totalDegree = 1 := by
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [MvPolynomial.totalDegree_C, hl₀.totalDegree hl₀0]; omega), hl₀.totalDegree hl₀0]
  have hR_deg1 : (R_k - R₀).totalDegree ≤ 1 := by
    by_cases hRz : R_k - R₀ = 0
    · simp [hRz]
    · have hl_ne : l₀ + MvPolynomial.C a₀ ≠ 0 := fun h0 => by simp [h0] at hl_deg
      have hm := totalDegree_mul_eq hl_ne hRz
      rw [← hP_sub, hl_deg] at hm
      omega
  have hR_eq : R_k - R₀ = MvPolynomial.homogeneousComponent 1 (R_k - R₀) +
      MvPolynomial.homogeneousComponent 0 (R_k - R₀) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (R_k - R₀)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR_deg1 with h0 | h1
    · rw [h0, Finset.range_one, Finset.sum_singleton, MvPolynomial.homogeneousComponent_eq_zero 1 _ (by omega),
        zero_add]
    · rw [h1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, add_comm]
  obtain ⟨d, hd⟩ : ∃ d : F, MvPolynomial.homogeneousComponent 0 (R_k - R₀) = MvPolynomial.C d :=
    ⟨_, MvPolynomial.homogeneousComponent_zero _⟩
  let M : MvPolynomial (Fin 7) F := MvPolynomial.homogeneousComponent 1 (R_k - R₀)
  have hM : M.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 _
  refine ⟨M, hM, ?_⟩
  rw [hP_sub, hR_eq, hd]
  have hm := fun (n : ℕ) {q : MvPolynomial (Fin 7) F} (hq : q.IsHomogeneous n) (hn : (2 : ℕ) ≠ n) =>
    (MvPolynomial.homogeneousComponent_of_mem hq).trans (ite_eq_right hn)
  rw [show (l₀ + MvPolynomial.C a₀) * (M + MvPolynomial.C d) =
      M * l₀ + (a₀ • M + d • l₀) + MvPolynomial.C (a₀ * d) by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring,
    map_add, map_add, MvPolynomial.homogeneousComponent_eq_self (hM.mul hl₀),
    hm 1 ((isHomogeneous_smul a₀ hM).add (isHomogeneous_smul d hl₀)) (by decide),
    hm 0 (MvPolynomial.isHomogeneous_C (Fin 7) (a₀ * d)) (by decide), add_zero, add_zero]

private lemma d5_m_other_2_diff {F : Type*} [Field F] {D : ℕ} (hD5 : 5 ≤ D)
    {l₁ l₂ : MvPolynomial (Fin 7) F}
    (hl₁ : l₁.IsHomogeneous 1) (hl₁0 : l₁ ≠ 0) (hl₂ : l₂.IsHomogeneous 1) (hl₂0 : l₂ ≠ 0)
    {P_k P₀ R_k R₀ : MvPolynomial (Fin 7) F} {a_k a₀ b_k b₀ : F}
    (hPk : P_k = (l₁ + MvPolynomial.C a_k) * (l₂ + MvPolynomial.C b_k) * R_k)
    (hP₀ : P₀ = (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b₀) * R₀)
    (hRk_deg : R_k.totalDegree ≤ D - 2) (hR₀_deg : R₀.totalDegree ≤ D - 2)
    (hRtop : MvPolynomial.homogeneousComponent (D - 2) R_k = MvPolynomial.homogeneousComponent (D - 2) R₀)
    (hRtop_ne : MvPolynomial.homogeneousComponent (D - 2) R₀ ≠ 0)
    (hndvd1 : ¬ l₁ ∣ MvPolynomial.homogeneousComponent (D - 2) R₀)
    (hndvd2 : ¬ l₂ ∣ MvPolynomial.homogeneousComponent (D - 2) R₀)
    (hdiff : (P_k - P₀).totalDegree ≤ 2) :
    MvPolynomial.homogeneousComponent 2 (P_k - P₀) ∈
      Submodule.span F ({MvPolynomial.X 0 * MvPolynomial.X 1, l₁ * l₂} : Set _) := by
  have hB_eq : (l₁ + MvPolynomial.C a_k) * (l₂ + MvPolynomial.C b_k) =
      (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b₀) := by
    by_cases hass : Associated l₁ l₂
    · obtain ⟨γ, hγ0, hγ⟩ := associated_of_isHomogeneous_one_iff.mp hass
      have hfac : ∀ (a b : F) (R : MvPolynomial (Fin 7) F),
          (l₁ + MvPolynomial.C a) * (l₂ + MvPolynomial.C b) * R =
          (l₁ + MvPolynomial.C a) * (l₁ + MvPolynomial.C (γ⁻¹ * b)) * (MvPolynomial.C γ * R) := fun a b R => by
        have hgg : (MvPolynomial.C γ : MvPolynomial (Fin 7) F) * MvPolynomial.C (γ⁻¹ * b) = MvPolynomial.C b := by
          rw [← map_mul, mul_inv_cancel_left₀ hγ0]
        calc (l₁ + MvPolynomial.C a) * (l₂ + MvPolynomial.C b) * R
            = (l₁ + MvPolynomial.C a) * (MvPolynomial.C γ * l₁ + MvPolynomial.C γ * MvPolynomial.C (γ⁻¹ * b)) * R := by
                rw [hγ, Algebra.smul_def, MvPolynomial.algebraMap_eq, hgg]
          _ = (l₁ + MvPolynomial.C a) * (l₁ + MvPolynomial.C (γ⁻¹ * b)) * (MvPolynomial.C γ * R) := by ring
      have hRc_deg : ∀ {R : MvPolynomial (Fin 7) F}, R.totalDegree ≤ D - 2 → (MvPolynomial.C γ * R).totalDegree ≤ D - 2 :=
        fun hR => (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hR)
      have hRc_top : MvPolynomial.homogeneousComponent (D - 2) (MvPolynomial.C γ * R_k) =
          MvPolynomial.homogeneousComponent (D - 2) (MvPolynomial.C γ * R₀) := by
        rw [MvPolynomial.homogeneousComponent_C_mul, MvPolynomial.homogeneousComponent_C_mul, hRtop]
      have hndvd_c : ¬ l₁ ∣ MvPolynomial.homogeneousComponent (D - 2) (MvPolynomial.C γ * R₀) := by
        rw [MvPolynomial.homogeneousComponent_C_mul]
        intro ⟨q, hq⟩
        exact hndvd1 ⟨MvPolynomial.C γ⁻¹ * q, by
          calc MvPolynomial.homogeneousComponent (D - 2) R₀
              = MvPolynomial.C γ⁻¹ * (MvPolynomial.C γ * MvPolynomial.homogeneousComponent (D - 2) R₀) := by
                  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hγ0, map_one, one_mul]
            _ = _ := by rw [hq]; ring⟩
      have hu := direct_psi_factor_uniqueness (P₁ := P_k) (P₂ := P₀) (m₀ := 2) (D := D)
        (a₁ := ![a_k, γ⁻¹ * b_k]) (a₂ := ![a₀, γ⁻¹ * b₀]) hl₁ hl₁0 hdiff (by omega)
        (by rw [hPk, hfac a_k b_k R_k, Fin.prod_univ_two]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc])
        (by rw [hP₀, hfac a₀ b₀ R₀, Fin.prod_univ_two]; simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc])
        (hRc_deg hRk_deg) (hRc_deg hR₀_deg) hRc_top (hRc_top ▸ hndvd_c)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hu
      have hmulγ := congrArg (MvPolynomial.C γ * ·) hu
      have hswap : ∀ b : F, (MvPolynomial.C γ : MvPolynomial (Fin 7) F) * ((l₁ + MvPolynomial.C a₀) * (l₁ + MvPolynomial.C (γ⁻¹ * b))) =
          (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b) := fun b => by
        have hgg : (MvPolynomial.C γ : MvPolynomial (Fin 7) F) * MvPolynomial.C (γ⁻¹ * b) = MvPolynomial.C b := by
          rw [← map_mul, mul_inv_cancel_left₀ hγ0]
        calc (MvPolynomial.C γ : MvPolynomial (Fin 7) F) * ((l₁ + MvPolynomial.C a₀) * (l₁ + MvPolynomial.C (γ⁻¹ * b)))
            = (l₁ + MvPolynomial.C a₀) * (MvPolynomial.C γ * l₁ + MvPolynomial.C γ * MvPolynomial.C (γ⁻¹ * b)) := by ring
          _ = (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b) := by
                rw [hgg, hγ, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hswap_k : (MvPolynomial.C γ : MvPolynomial (Fin 7) F) * ((l₁ + MvPolynomial.C a_k) * (l₁ + MvPolynomial.C (γ⁻¹ * b_k))) =
          (l₁ + MvPolynomial.C a_k) * (l₂ + MvPolynomial.C b_k) := by
        have hgg : (MvPolynomial.C γ : MvPolynomial (Fin 7) F) * MvPolynomial.C (γ⁻¹ * b_k) = MvPolynomial.C b_k := by
          rw [← map_mul, mul_inv_cancel_left₀ hγ0]
        calc (MvPolynomial.C γ : MvPolynomial (Fin 7) F) * ((l₁ + MvPolynomial.C a_k) * (l₁ + MvPolynomial.C (γ⁻¹ * b_k)))
            = (l₁ + MvPolynomial.C a_k) * (MvPolynomial.C γ * l₁ + MvPolynomial.C γ * MvPolynomial.C (γ⁻¹ * b_k)) := by ring
          _ = (l₁ + MvPolynomial.C a_k) * (l₂ + MvPolynomial.C b_k) := by
                rw [hgg, hγ, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hswap_k] at hmulγ
      rw [show (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b₀) =
          MvPolynomial.C γ * ((l₁ + MvPolynomial.C a₀) * (l₁ + MvPolynomial.C (γ⁻¹ * b₀))) from
        (hswap b₀).symm]
      exact hmulγ
    · have hl₁p : Prime l₁ := mvPolynomial_prime_of_totalDegree_one (hl₁.totalDegree hl₁0)
      have hl₂p : Prime l₂ := mvPolynomial_prime_of_totalDegree_one (hl₂.totalDegree hl₂0)
      have hR₀_deg_eq : R₀.totalDegree = D - 2 :=
        le_antisymm hR₀_deg (by by_contra hlt; exact hRtop_ne (MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)))
      have hR_deg1 : ∀ (l : MvPolynomial (Fin 7) F) (b : F) {R : MvPolynomial (Fin 7) F},
          l.IsHomogeneous 1 → l ≠ 0 → R.totalDegree ≤ D - 2 → ((l + MvPolynomial.C b) * R).totalDegree ≤ D - 1 :=
        fun l b R hl_hom hl_ne hR => (MvPolynomial.totalDegree_mul _ _).trans (by
          have hd1 : (l + MvPolynomial.C b).totalDegree = 1 := by
            rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
              (by rw [MvPolynomial.totalDegree_C, hl_hom.totalDegree hl_ne]; omega), hl_hom.totalDegree hl_ne]
          omega)
      have hR_top1 : ∀ (l : MvPolynomial (Fin 7) F) (b : F) {R : MvPolynomial (Fin 7) F},
          l.IsHomogeneous 1 → l ≠ 0 → R.totalDegree ≤ D - 2 →
          MvPolynomial.homogeneousComponent (D - 1) ((l + MvPolynomial.C b) * R) =
            l * MvPolynomial.homogeneousComponent (D - 2) R := by
        intro l b R hl_hom hl_ne hR
        have hCR : (MvPolynomial.C b * R).totalDegree < D - 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans_lt (by rw [MvPolynomial.totalDegree_C, zero_add]; omega)
        have hhm : MvPolynomial.homogeneousComponent (D - 1) (l * R) =
            l * MvPolynomial.homogeneousComponent (D - 2) R := by
          conv_lhs => arg 2; arg 2; rw [← sum_homogeneousComponent_of_le hR]
          rw [Finset.mul_sum, map_sum, Finset.sum_eq_single (D - 2)]
          · have hD_eq : D - 1 = 1 + (D - 2) := by omega
            conv_lhs => arg 1; rw [hD_eq]
            exact MvPolynomial.homogeneousComponent_eq_self
              (hl_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous (D - 2) R))
          · intro i _ hi
            exact (MvPolynomial.homogeneousComponent_of_mem (hl_hom.mul
              (MvPolynomial.homogeneousComponent_isHomogeneous i R))).trans (ite_eq_right (by omega))
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [show (l + MvPolynomial.C b) * R = l * R + MvPolynomial.C b * R by ring, map_add,
          MvPolynomial.homogeneousComponent_eq_zero (D - 1) _ hCR, add_zero, hhm]
      have ha : l₁ + MvPolynomial.C a_k = l₁ + MvPolynomial.C a₀ := by
        have ht_eq : MvPolynomial.homogeneousComponent (D - 1) ((l₂ + MvPolynomial.C b_k) * R_k) =
            MvPolynomial.homogeneousComponent (D - 1) ((l₂ + MvPolynomial.C b₀) * R₀) := by
          rw [hR_top1 l₂ b_k hl₂ hl₂0 hRk_deg, hR_top1 l₂ b₀ hl₂ hl₂0 hR₀_deg, hRtop]
        have hnd : ¬ l₁ ∣ MvPolynomial.homogeneousComponent (D - 1) ((l₂ + MvPolynomial.C b₀) * R₀) := by
          rw [hR_top1 l₂ b₀ hl₂ hl₂0 hR₀_deg]
          intro hd
          rcases hl₁p.dvd_or_dvd hd with ⟨q, hq⟩ | hR
          · rcases hl₂p.irreducible.isUnit_or_isUnit hq with h1u | hqu
            · exact hl₁p.not_isUnit h1u
            · obtain ⟨uc, huc⟩ := hqu; exact hass ⟨uc, by rw [hq, huc]⟩
          · exact hndvd1 hR
        simpa using direct_psi_factor_uniqueness (P₁ := P_k) (P₂ := P₀) (m₀ := 1) (D := D)
          (a₁ := fun _ => a_k) (a₂ := fun _ => a₀) hl₁ hl₁0 hdiff (by omega)
          (by rw [hPk]; simp [mul_assoc]) (by rw [hP₀]; simp [mul_assoc])
          (hR_deg1 l₂ b_k hl₂ hl₂0 hRk_deg) (hR_deg1 l₂ b₀ hl₂ hl₂0 hR₀_deg) ht_eq (ht_eq ▸ hnd)
      have hb : l₂ + MvPolynomial.C b_k = l₂ + MvPolynomial.C b₀ := by
        have ht_eq : MvPolynomial.homogeneousComponent (D - 1) ((l₁ + MvPolynomial.C a_k) * R_k) =
            MvPolynomial.homogeneousComponent (D - 1) ((l₁ + MvPolynomial.C a₀) * R₀) := by
          rw [hR_top1 l₁ a_k hl₁ hl₁0 hRk_deg, hR_top1 l₁ a₀ hl₁ hl₁0 hR₀_deg, hRtop]
        have hnd : ¬ l₂ ∣ MvPolynomial.homogeneousComponent (D - 1) ((l₁ + MvPolynomial.C a₀) * R₀) := by
          rw [hR_top1 l₁ a₀ hl₁ hl₁0 hR₀_deg]
          intro hd
          rcases hl₂p.dvd_or_dvd hd with ⟨q, hq⟩ | hR
          · rcases hl₁p.irreducible.isUnit_or_isUnit hq with h2u | hqu
            · exact hl₂p.not_isUnit h2u
            · obtain ⟨uc, huc⟩ := hqu; exact hass ⟨uc⁻¹, by rw [hq, ← huc, mul_assoc, Units.mul_inv, mul_one]⟩
          · exact hndvd2 hR
        simpa using direct_psi_factor_uniqueness (P₁ := P_k) (P₂ := P₀) (m₀ := 1) (D := D)
          (a₁ := fun _ => b_k) (a₂ := fun _ => b₀) hl₂ hl₂0 hdiff (by omega)
          (by rw [hPk]; simp; ring) (by rw [hP₀]; simp; ring)
          (hR_deg1 l₁ a_k hl₁ hl₁0 hRk_deg) (hR_deg1 l₁ a₀ hl₁ hl₁0 hR₀_deg) ht_eq (ht_eq ▸ hnd)
      rw [ha, hb]
  let B := (l₁ + MvPolynomial.C a₀) * (l₂ + MvPolynomial.C b₀)
  have hP_sub : P_k - P₀ = B * (R_k - R₀) := by rw [hPk, hP₀, hB_eq]; ring
  have hB1 : (l₁ + MvPolynomial.C a₀).totalDegree = 1 := by
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [MvPolynomial.totalDegree_C, hl₁.totalDegree hl₁0]; omega), hl₁.totalDegree hl₁0]
  have hB2 : (l₂ + MvPolynomial.C b₀).totalDegree = 1 := by
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rw [MvPolynomial.totalDegree_C, hl₂.totalDegree hl₂0]; omega), hl₂.totalDegree hl₂0]
  have hB_deg : B.totalDegree = 2 := by
    rw [totalDegree_mul_eq (fun h0 => by simp [h0] at hB1) (fun h0 => by simp [h0] at hB2), hB1, hB2]
  obtain ⟨c, hc⟩ : ∃ c : F, R_k - R₀ = MvPolynomial.C c := by
    by_cases hRz : R_k - R₀ = 0
    · exact ⟨0, by simp [hRz]⟩
    · have hB_ne : B ≠ 0 := fun h0 => by
        rw [h0, MvPolynomial.totalDegree_zero] at hB_deg
        exact absurd hB_deg (by decide)
      have hm := totalDegree_mul_eq hB_ne hRz
      rw [← hP_sub, hB_deg] at hm
      have hd0 : (R_k - R₀).totalDegree = 0 := by omega
      have hs0 : MvPolynomial.homogeneousComponent 0 (R_k - R₀) = R_k - R₀ := by
        have hs := MvPolynomial.sum_homogeneousComponent (R_k - R₀)
        rwa [hd0, Finset.range_one, Finset.sum_singleton] at hs
      rw [← hs0, MvPolynomial.homogeneousComponent_zero]
      exact ⟨_, rfl⟩
  have hm := fun (n : ℕ) {q : MvPolynomial (Fin 7) F} (hq : q.IsHomogeneous n) (hn : (2 : ℕ) ≠ n) =>
    (MvPolynomial.homogeneousComponent_of_mem hq).trans (ite_eq_right hn)
  rw [hP_sub, hc, show B * MvPolynomial.C c = c • (l₁ * l₂) +
      c • (a₀ • l₂ + b₀ • l₁) + MvPolynomial.C (a₀ * b₀ * c) by
    dsimp only [B]; simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring,
    map_add, map_add, MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_smul c (hl₁.mul hl₂)),
    hm 1 (isHomogeneous_smul c ((isHomogeneous_smul a₀ hl₂).add (isHomogeneous_smul b₀ hl₁))) (by decide),
    hm 0 (MvPolynomial.isHomogeneous_C (Fin 7) (a₀ * b₀ * c)) (by decide), add_zero, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

private lemma d5_m_other_ge3_eq {F : Type*} [Field F] {D : ℕ}
    {B_k B₀ : List (MvPolynomial (Fin 7) F)} {P_k P₀ R_k R₀ : MvPolynomial (Fin 7) F}
    (hB₀_len : 3 ≤ B₀.length) (hBk_len : B_k.length = B₀.length)
    (hB₀_le : B₀.length + 2 ≤ D)
    (hBk_deg1 : ∀ u ∈ B_k, u.totalDegree = 1) (hB₀_deg1 : ∀ u ∈ B₀, u.totalDegree = 1)
    (hPk : P_k = B_k.prod * R_k) (hP₀ : P₀ = B₀.prod * R₀)
    (hRk_deg : R_k.totalDegree ≤ D - B₀.length) (hR₀_deg : R₀.totalDegree ≤ D - B₀.length)
    (hRtop : MvPolynomial.homogeneousComponent (D - B₀.length) R_k =
      MvPolynomial.homogeneousComponent (D - B₀.length) R₀)
    (hRtop_ne : MvPolynomial.homogeneousComponent (D - B₀.length) R₀ ≠ 0)
    (hcoprime : ∀ ℓ ∈ B₀.map (MvPolynomial.homogeneousComponent 1),
      ¬ ℓ ∣ MvPolynomial.homogeneousComponent (D - B₀.length) R₀)
    (hnot_single : B₀.length + 3 ≤ D ∨
      ¬ ∃ g : MvPolynomial (Fin 7) F, ∀ ℓ ∈ B₀.map (MvPolynomial.homogeneousComponent 1), Associated ℓ g)
    (hdiff : (P_k - P₀).totalDegree ≤ 2)
    (hPtop : MvPolynomial.homogeneousComponent D P_k = MvPolynomial.homogeneousComponent D P₀) :
    P_k = P₀ := by
  classical
  let hom1 : MvPolynomial (Fin 7) F → MvPolynomial (Fin 7) F := MvPolynomial.homogeneousComponent 1
  let M₀ := B₀.map hom1
  let Mk := B_k.map hom1
  have hM_prop : ∀ (L : List (MvPolynomial (Fin 7) F)), (∀ u ∈ L, u.totalDegree = 1) →
      ∀ ℓ ∈ L.map hom1, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 := fun L hL ℓ hℓ => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
    have hune : u ≠ 0 := fun h0 => by have := hL u hu; simp [h0] at this
    exact ⟨MvPolynomial.homogeneousComponent_isHomogeneous 1 u,
      by have := homogeneousComponent_top_ne_zero hune; rwa [hL u hu] at this⟩
  have hM₀ := hM_prop B₀ hB₀_deg1
  have hMk := hM_prop B_k hBk_deg1
  have hM₀_prime : ∀ ℓ ∈ M₀, Prime ℓ := fun ℓ hℓ =>
    mvPolynomial_prime_of_totalDegree_one ((hM₀ ℓ hℓ).1.totalDegree (hM₀ ℓ hℓ).2)
  have hMk_prime : ∀ ℓ ∈ Mk, Prime ℓ := fun ℓ hℓ =>
    mvPolynomial_prime_of_totalDegree_one ((hMk ℓ hℓ).1.totalDegree (hMk ℓ hℓ).2)
  have hR₀_deg_eq : R₀.totalDegree = D - B₀.length :=
    le_antisymm hR₀_deg (by by_contra hlt; exact hRtop_ne (MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)))
  have hRk_deg_eq : R_k.totalDegree = D - B₀.length :=
    le_antisymm hRk_deg (by by_contra hlt; exact hRtop_ne (hRtop ▸ MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)))
  have hP_top_split : ∀ (B : List (MvPolynomial (Fin 7) F)) (R : MvPolynomial (Fin 7) F),
      (∀ u ∈ B, u.totalDegree = 1) → R.totalDegree = D - B.length → B.length ≤ D →
      MvPolynomial.homogeneousComponent D (B.prod * R) =
        (B.map hom1).prod * MvPolynomial.homogeneousComponent (D - B.length) R := by
    intro B R hB1 hRd hBD
    have hB_top := affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero hB1
    simp only [map_one, one_mul] at hB_top
    have hmul := homogeneousComponent_top_mul B.prod R
    rw [hB_top.1, hRd, Nat.add_sub_cancel' hBD] at hmul
    rw [hmul, hB_top.2]
  have hprod_eq : Mk.prod * MvPolynomial.homogeneousComponent (D - B₀.length) R₀ =
      M₀.prod * MvPolynomial.homogeneousComponent (D - B₀.length) R₀ := by
    have h1 := hP_top_split B_k R_k hBk_deg1 (by omega) (by omega)
    have h2 := hP_top_split B₀ R₀ hB₀_deg1 hR₀_deg_eq (by omega)
    rw [hBk_len, hRtop] at h1
    rw [← hPk, hPtop, hP₀] at h1
    exact h1.symm.trans h2
  have hM_prod_eq : Mk.prod = M₀.prod := mul_right_cancel₀ hRtop_ne hprod_eq
  have hass_prod : Associated Mk.prod M₀.prod := by rw [hM_prod_eq]
  obtain ⟨B', hperm_B', hfa_B'⟩ := associated_list_prod_prime_perm hMk_prime hM₀_prime hass_prod
  obtain ⟨reps, hreps_mem, hreps_pw, hreps_cov⟩ := dedupAssoc_exists M₀ hM₀
  have hreps_cov_k : ∀ u ∈ B_k, ∃ g ∈ reps, Associated (hom1 u) g := by
    intro u hu
    have huM : hom1 u ∈ Mk := List.mem_map_of_mem hu
    obtain ⟨ℓ, hℓM₀, w, hℓw⟩ := prime_dvd_list_prod (hMk_prime _ huM)
      (dvd_trans (List.dvd_prod huM) hass_prod.dvd)
    rcases (hM₀_prime ℓ hℓM₀).irreducible.isUnit_or_isUnit hℓw with huu | hwu
    · exact absurd huu (hMk_prime _ huM).not_isUnit
    · obtain ⟨uc, huc⟩ := hwu
      obtain ⟨g, hgr, hℓg⟩ := hreps_cov ℓ hℓM₀
      exact ⟨g, hgr, Associated.trans ⟨uc, by rw [hℓw, huc]⟩ hℓg⟩
  have hclass_ass : ∀ g ∈ reps, ∃ α : F, α ≠ 0 ∧
      (B_k.filter (fun u => decide (Associated (hom1 u) g))).prod =
        MvPolynomial.C α * (B₀.filter (fun u => decide (Associated (hom1 u) g))).prod := by
    intro g hg
    obtain ⟨hg1, hg0⟩ := hreps_mem g hg
    let p_g : MvPolynomial (Fin 7) F → Bool := fun u => decide (Associated (hom1 u) g)
    let B_in0 := B₀.filter p_g
    let B_out0 := B₀.filter (fun u => !p_g u)
    let m₀ := B_in0.length
    have hm₀_eq : (B_k.filter p_g).length = m₀ := by
      let q_g : MvPolynomial (Fin 7) F → Bool := fun x => decide (Associated x g)
      have hq_inv : ∀ x y : MvPolynomial (Fin 7) F, Associated x y → q_g x = q_g y := fun x y hxy => by
        simp only [q_g, decide_eq_decide]; exact ⟨fun h1 => hxy.symm.trans h1, fun h1 => hxy.trans h1⟩
      have h1 : (B_k.filter p_g).length = (Mk.filter q_g).length := by
        simp [p_g, q_g, Mk, List.filter_map, Function.comp_def]
      have h2 : m₀ = (M₀.filter q_g).length := by
        simp [m₀, B_in0, p_g, q_g, M₀, List.filter_map, Function.comp_def]
      rw [h1, h2, forall₂_associated_filter_length q_g hq_inv hfa_B', (hperm_B'.filter _).length_eq]
    by_cases hm₀0 : m₀ = 0
    · have hb0_nil : B₀.filter p_g = [] := List.length_eq_zero_iff.mp hm₀0
      have hbk_nil : B_k.filter p_g = [] := List.length_eq_zero_iff.mp (hm₀_eq.trans hm₀0)
      refine ⟨1, one_ne_zero, ?_⟩
      dsimp only [p_g] at hb0_nil hbk_nil ⊢
      rw [hb0_nil, hbk_nil]
      simp
    · have hm₀_pos : 1 ≤ m₀ := Nat.pos_of_ne_zero hm₀0
      have hmD : m₀ + 3 ≤ D := by
        rcases hnot_single with hlen3 | hns
        · exact le_trans (Nat.add_le_add_right (List.length_filter_le p_g B₀) 3) hlen3
        · push Not at hns
          obtain ⟨ℓ₁, hℓ₁M₀, hℓ₁g⟩ := hns g
          obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hℓ₁M₀
          have hu₁_out : u₁ ∈ B_out0 := List.mem_filter.mpr ⟨hu₁, by dsimp only [p_g, hom1]; rw [decide_eq_false hℓ₁g]; rfl⟩
          have hout_pos : 1 ≤ B_out0.length := List.length_pos_of_mem hu₁_out
          have hlen_sum : m₀ + B_out0.length = B₀.length := by
            simpa [m₀, B_in0, B_out0, List.length_append] using (list_perm_filter_not p_g B₀).length_eq.symm
          omega
      have hsplit : ∀ (B : List (MvPolynomial (Fin 7) F)) (R : MvPolynomial (Fin 7) F)
          (hB1 : ∀ u ∈ B, u.totalDegree = 1) (hlenB : B.length = B₀.length) (hlen_in : (B.filter p_g).length = m₀)
          (hRd : R.totalDegree = D - B₀.length),
          ∃ (c_in : F) (a_in : Fin m₀ → F) (R' : MvPolynomial (Fin 7) F),
            c_in ≠ 0 ∧ R'.totalDegree = D - m₀ ∧
            (B.filter p_g).prod = MvPolynomial.C c_in * ∏ j : Fin m₀, (g + MvPolynomial.C (a_in j)) ∧
            B.prod * R = (∏ j : Fin m₀, (g + MvPolynomial.C (a_in j))) * R' ∧
            MvPolynomial.homogeneousComponent (D - m₀) R' =
              MvPolynomial.C c_in * ((B.filter (fun u => !p_g u)).map hom1).prod *
                MvPolynomial.homogeneousComponent (D - B₀.length) R := by
        intro B R hB1 hlenB hlen_in hRd
        let Bin := B.filter p_g; let Bout := B.filter (fun u => !p_g u)
        have hpermB := list_perm_filter_not p_g B
        have hBin_shift : ∀ u ∈ Bin, ∃ c a : F, c ≠ 0 ∧ u = MvPolynomial.C c * (g + MvPolynomial.C a) :=
          fun u hu => affine_factor_shift (hB1 u (List.mem_filter.mp hu).1) (of_decide_eq_true (List.mem_filter.mp hu).2)
        choose cu au hcu0 hcu_eq using fun j : Fin Bin.length => hBin_shift (Bin[j]) (List.get_mem Bin j)
        let e : Fin m₀ ≃ Fin Bin.length := finCongr hlen_in.symm
        let c_in := ∏ j : Fin Bin.length, cu j
        let a_in : Fin m₀ → F := au ∘ e
        have hc_in0 : c_in ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hcu0 j
        have hBin_m₀ : Bin.prod = MvPolynomial.C c_in * ∏ j : Fin m₀, (g + MvPolynomial.C (a_in j)) := by
          have h1 : Bin.prod = MvPolynomial.C c_in * ∏ j : Fin Bin.length, (g + MvPolynomial.C (au j)) := by
            calc Bin.prod = ∏ j : Fin Bin.length, Bin[j] := by rw [← List.prod_ofFn]; simp
              _ = ∏ j : Fin Bin.length, (MvPolynomial.C (cu j) * (g + MvPolynomial.C (au j))) :=
                    Finset.prod_congr rfl fun j _ => hcu_eq j
              _ = MvPolynomial.C c_in * ∏ j : Fin Bin.length, (g + MvPolynomial.C (au j)) := by
                    rw [Finset.prod_mul_distrib, map_prod]
          rw [h1]; congr 1
          exact (Fintype.prod_equiv e (fun j => g + MvPolynomial.C (a_in j))
            (fun j => g + MvPolynomial.C (au j)) fun _ => rfl).symm
        have hBout_1 : ∀ u ∈ Bout, u.totalDegree = 1 := fun u hu => hB1 u (List.mem_filter.mp hu).1
        have hm₀_le : m₀ ≤ B₀.length := List.length_filter_le p_g B₀
        have hBout_len : Bout.length = B₀.length - m₀ := by
          have := hpermB.length_eq; simp only [List.length_append] at this
          have : m₀ + Bout.length = B₀.length := by rw [← hlen_in, ← hlenB]; exact this.symm
          omega
        obtain ⟨hBout_deg, hBout_top⟩ := affine_list_top hc_in0 hBout_1
        have hCR_deg : (MvPolynomial.C c_in * Bout.prod * R).totalDegree = D - m₀ := by
          have hCR_ne : MvPolynomial.C c_in * Bout.prod ≠ 0 := fun h0 => by
            have hBt := congrArg (MvPolynomial.homogeneousComponent Bout.length) h0
            rw [hBout_top, map_zero] at hBt
            exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc_in0)
              (List.prod_ne_zero fun h => (hM_prop Bout hBout_1 0 h).2 rfl) hBt
          have hRne : R ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hRd; omega
          rw [totalDegree_mul_eq hCR_ne hRne, hBout_deg, hBout_len, hRd]; omega
        have hCR_top : MvPolynomial.homogeneousComponent (D - m₀) (MvPolynomial.C c_in * Bout.prod * R) =
            MvPolynomial.C c_in * (Bout.map hom1).prod * MvPolynomial.homogeneousComponent (D - B₀.length) R := by
          have hmul := homogeneousComponent_top_mul (MvPolynomial.C c_in * Bout.prod) R
          rw [hBout_deg, hBout_len, hRd, show B₀.length - m₀ + (D - B₀.length) = D - m₀ by omega] at hmul
          rw [hmul, ← hBout_len, hBout_top]
        refine ⟨c_in, a_in, MvPolynomial.C c_in * Bout.prod * R, hc_in0, hCR_deg, hBin_m₀, ?_, hCR_top⟩
        calc B.prod * R = (Bin.prod * Bout.prod) * R := by
              simpa [List.prod_append] using congrArg (· * R) hpermB.prod_eq
          _ = (∏ j : Fin m₀, (g + MvPolynomial.C (a_in j))) * (MvPolynomial.C c_in * Bout.prod * R) := by
              rw [hBin_m₀]; ring
      obtain ⟨c_in0, a_in0, R'₀, hc_in0, hR'₀_deg, hBin0_prod, hP₀_split, hR'₀_top⟩ :=
        hsplit B₀ R₀ hB₀_deg1 rfl rfl hR₀_deg_eq
      obtain ⟨c_ink, a_ink, R'_k, hc_ink, hR'k_deg, hBink_prod, hPk_split, _⟩ :=
        hsplit B_k R_k hBk_deg1 hBk_len hm₀_eq hRk_deg_eq
      have hR'_top_eq : MvPolynomial.homogeneousComponent (D - m₀) R'_k =
          MvPolynomial.homogeneousComponent (D - m₀) R'₀ := by
        have hD_add : D = m₀ + (D - m₀) := (Nat.add_sub_cancel' (by omega)).symm
        have htk := linear_shift_prod_top hg1 hg0 a_ink
        have ht0 := linear_shift_prod_top hg1 hg0 a_in0
        have hPk_d := homogeneousComponent_top_mul (∏ j : Fin m₀, (g + MvPolynomial.C (a_ink j))) R'_k
        have hP0_d := homogeneousComponent_top_mul (∏ j : Fin m₀, (g + MvPolynomial.C (a_in0 j))) R'₀
        rw [htk.1, hR'k_deg, ← hD_add, ← hPk_split, ← hPk, htk.2] at hPk_d
        rw [ht0.1, hR'₀_deg, ← hD_add, ← hP₀_split, ← hP₀, ht0.2] at hP0_d
        exact mul_left_cancel₀ (pow_ne_zero m₀ hg0) (hPk_d.symm.trans (hPtop.trans hP0_d))
      have hndvd : ¬ g ∣ MvPolynomial.homogeneousComponent (D - m₀) R'₀ := by
        rw [hR'₀_top]
        intro hdvd
        have hg_prime : Prime g := mvPolynomial_prime_of_totalDegree_one (hg1.totalDegree hg0)
        rcases hg_prime.dvd_or_dvd hdvd with hCB | hR0d
        · rcases hg_prime.dvd_or_dvd hCB with hC | hB
          · have hcu : IsUnit (MvPolynomial.C c_in0 : MvPolynomial (Fin 7) F) :=
              ⟨⟨MvPolynomial.C c_in0, MvPolynomial.C c_in0⁻¹,
                by rw [← map_mul, mul_inv_cancel₀ hc_in0, map_one],
                by rw [← map_mul, inv_mul_cancel₀ hc_in0, map_one]⟩, rfl⟩
            exact hg_prime.not_isUnit (isUnit_of_dvd_unit hC hcu)
          · obtain ⟨ℓ, hℓmem, hgdvd⟩ := prime_dvd_list_prod hg_prime hB
            obtain ⟨w, hw_mem, rfl⟩ := List.mem_map.mp hℓmem
            have hw_out := List.mem_filter.mp hw_mem
            have hw_prime : Prime (hom1 w) := hM₀_prime _ (List.mem_map_of_mem hw_out.1)
            obtain ⟨q', hq'⟩ := hgdvd
            rcases hw_prime.irreducible.isUnit_or_isUnit hq' with hgu | hqu
            · exact absurd hgu hg_prime.not_isUnit
            · obtain ⟨uc, huc⟩ := hqu
              have hfalse : p_g w = true := decide_eq_true (Associated.symm ⟨uc, by rw [hq', huc]⟩)
              simp [hfalse] at hw_out
        · have : 0 < B_in0.length := hm₀_pos
          obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_length_pos this
          have hu₀_in := List.mem_filter.mp hu₀
          have hass_ug : Associated (hom1 u₀) g := of_decide_eq_true hu₀_in.2
          exact hcoprime (hom1 u₀) (List.mem_map_of_mem hu₀_in.1) (dvd_trans hass_ug.dvd hR0d)
      have huniq := direct_psi_factor_uniqueness hg1 hg0 hdiff hmD (hPk.trans hPk_split)
        (hP₀.trans hP₀_split) hR'k_deg.le hR'₀_deg.le hR'_top_eq (hR'_top_eq ▸ hndvd)
      refine ⟨c_ink * c_in0⁻¹, mul_ne_zero hc_ink (inv_ne_zero hc_in0), ?_⟩
      have hsc : (MvPolynomial.C c_ink : MvPolynomial (Fin 7) F) =
          MvPolynomial.C (c_ink * c_in0⁻¹) * MvPolynomial.C c_in0 := by
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hc_in0, mul_one]
      rw [hBink_prod, hBin0_prod, huniq, hsc, mul_assoc]
  have hpart_ass : ∀ (rs : List (MvPolynomial (Fin 7) F)), (∀ g ∈ rs, g ∈ reps) →
      ∃ α : F, α ≠ 0 ∧ (rs.map fun g => (B_k.filter (fun u => decide (Associated (hom1 u) g))).prod).prod =
        MvPolynomial.C α * (rs.map fun g => (B₀.filter (fun u => decide (Associated (hom1 u) g))).prod).prod := by
    intro rs hrs
    induction rs with
    | nil => exact ⟨1, one_ne_zero, by simp⟩
    | cons g rs ih =>
      obtain ⟨αg, hαg0, hαg⟩ := hclass_ass g (hrs g (by simp))
      obtain ⟨αr, hαr0, hαr⟩ := ih fun g' hg' => hrs g' (by simp [hg'])
      refine ⟨αg * αr, mul_ne_zero hαg0 hαr0, ?_⟩
      simp only [List.map_cons, List.prod_cons, hαg, hαr, map_mul]; ring
  obtain ⟨α_all, hα_ne, hα_all⟩ := hpart_ass reps fun _ hg => hg
  have hdisj : reps.Pairwise (fun g₁ g₂ => ∀ u, ¬ (decide (Associated (hom1 u) g₁) = true ∧
      decide (Associated (hom1 u) g₂) = true)) :=
    hreps_pw.imp fun hne u ⟨h1, h2⟩ => hne ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
  have hB_eq_mul : B_k.prod = MvPolynomial.C α_all * B₀.prod := by
    rw [list_prod_partition_by_reps _ reps B_k
          (fun u hu => by obtain ⟨g, hgr, hass⟩ := hreps_cov_k u hu; exact ⟨g, hgr, decide_eq_true hass⟩) hdisj,
        list_prod_partition_by_reps _ reps B₀
          (fun u hu => by obtain ⟨g, hgr, hass⟩ := hreps_cov (hom1 u) (List.mem_map_of_mem hu); exact ⟨g, hgr, decide_eq_true hass⟩) hdisj]
    exact hα_all
  have hα_one : α_all = 1 := by
    have htk := (affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero hBk_deg1).2
    have htα := (affine_list_top hα_ne hB₀_deg1).2
    simp only [map_one, one_mul] at htk
    have htop_B := congrArg (MvPolynomial.homogeneousComponent B₀.length) hB_eq_mul
    have htk' : MvPolynomial.homogeneousComponent B₀.length B_k.prod = Mk.prod := by
      simpa [hBk_len] using htk
    rw [htk', htα, ← hM_prod_eq] at htop_B
    have hM₀_ne : Mk.prod ≠ 0 := List.prod_ne_zero fun h0 => (hMk 0 h0).2 rfl
    have hsub : MvPolynomial.C (α_all - 1) * Mk.prod = 0 := by
      rw [map_sub, sub_mul, map_one, one_mul, sub_eq_zero]; exact htop_B.symm
    exact sub_eq_zero.mp (by simpa using congrArg (MvPolynomial.eval 0) ((mul_eq_zero.mp hsub).resolve_right hM₀_ne))
  have hB_eq : B_k.prod = B₀.prod := by rw [hB_eq_mul, hα_one, map_one, one_mul]
  have hsub : P_k - P₀ = B₀.prod * (R_k - R₀) := by rw [hPk, hP₀, hB_eq]; ring
  by_cases hRz : R_k - R₀ = 0
  · exact sub_eq_zero.mp (by rw [hsub, hRz, mul_zero])
  · exfalso
    have hB0_top := affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero hB₀_deg1
    simp only [map_one, one_mul] at hB0_top
    have hB0_ne : B₀.prod ≠ 0 := List.prod_ne_zero fun h0 => by have := hB₀_deg1 0 h0; simp at this
    have hm := totalDegree_mul_eq hB0_ne hRz
    rw [← hsub, hB0_top.1] at hm
    omega

end Orbit3aCaseCore

/-! ## Section 5: Orbit 3a `m = 5` & Arbitrary-Depth Lower Bound (`6 ≤ C.productCount`) -/

section Orbit3aMain

private lemma not_associated_X0_X1 {F : Type*} [Field F] :
    ¬ Associated (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) (MvPolynomial.X 1) := by
  rintro ⟨u, hu⟩
  have h1 := congrArg (MvPolynomial.eval (Pi.single 1 (1 : F))) hu
  simp only [map_mul, MvPolynomial.eval_X] at h1
  rw [Pi.single_eq_of_ne (by decide : (0 : Fin 7) ≠ 1), Pi.single_eq_same, zero_mul] at h1
  exact zero_ne_one h1

private lemma split_deg1_list_by_X0_X1 {F : Type*} [Field F]
    (M : List (MvPolynomial (Fin 7) F)) (hM : ∀ ℓ ∈ M, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0) :
    ∃ (c : F) (vx vy : ℕ) (M_other : List (MvPolynomial (Fin 7) F)),
      c ≠ 0 ∧
      vx + vy + M_other.length = M.length ∧
      (∀ ℓ ∈ M_other, ℓ ∈ M ∧ ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧
        ¬ Associated ℓ (MvPolynomial.X 0) ∧ ¬ Associated ℓ (MvPolynomial.X 1)) ∧
      (∀ ℓ ∈ M, ¬ Associated ℓ (MvPolynomial.X 0) → ¬ Associated ℓ (MvPolynomial.X 1) → ℓ ∈ M_other) ∧
      M.prod = MvPolynomial.C c * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy * M_other.prod := by
  classical
  induction M with
  | nil => exact ⟨1, 0, 0, [], one_ne_zero, by simp, by simp, by simp, by simp⟩
  | cons ℓ M ih =>
    obtain ⟨hℓ1, hℓ0⟩ := hM ℓ (by simp)
    obtain ⟨c, vx, vy, M_other, hc0, hlen, hMo, hMo_rev, hprod⟩ := ih (fun x hx => hM x (by simp [hx]))
    by_cases hx0 : Associated ℓ (MvPolynomial.X 0)
    · obtain ⟨α, hα0, hα⟩ := associated_of_isHomogeneous_one_iff.mp (Associated.symm hx0)
      refine ⟨α * c, vx + 1, vy, M_other, mul_ne_zero hα0 hc0, by simp; omega,
        fun x hx => ⟨by simp [(hMo x hx).1], (hMo x hx).2⟩,
        fun x hx ha0 ha1 => by
          rcases List.mem_cons.mp hx with rfl | hxM
          · exact absurd hx0 ha0
          · exact hMo_rev x hxM ha0 ha1, ?_⟩
      rw [List.prod_cons, hprod, hα, Algebra.smul_def, MvPolynomial.algebraMap_eq, pow_succ', map_mul]
      ring
    · by_cases hx1 : Associated ℓ (MvPolynomial.X 1)
      · obtain ⟨α, hα0, hα⟩ := associated_of_isHomogeneous_one_iff.mp (Associated.symm hx1)
        refine ⟨α * c, vx, vy + 1, M_other, mul_ne_zero hα0 hc0, by simp; omega,
          fun x hx => ⟨by simp [(hMo x hx).1], (hMo x hx).2⟩,
          fun x hx ha0 ha1 => by
            rcases List.mem_cons.mp hx with rfl | hxM
            · exact absurd hx1 ha1
            · exact hMo_rev x hxM ha0 ha1, ?_⟩
        rw [List.prod_cons, hprod, hα, Algebra.smul_def, MvPolynomial.algebraMap_eq, pow_succ', map_mul]
        ring
      · refine ⟨c, vx, vy, ℓ :: M_other, hc0, by simp; omega, fun x hx => ?_, fun x hx ha0 ha1 => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxM
          · exact ⟨by simp, hℓ1, hℓ0, hx0, hx1⟩
          · exact ⟨by simp [(hMo x hxM).1], (hMo x hxM).2⟩
        · rcases List.mem_cons.mp hx with rfl | hxM
          · exact by simp
          · exact by simp [hMo_rev x hxM ha0 ha1]
        · rw [List.prod_cons, hprod, List.prod_cons]; ring

private lemma prime_pow_eq_cancel {F : Type*} [Field F]
    {p : MvPolynomial (Fin 7) F} (hp1 : p.IsHomogeneous 1) (hp0 : p ≠ 0)
    {c₁ c₂ : F} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {a₁ a₂ : ℕ}
    {L₁ L₂ : List (MvPolynomial (Fin 7) F)}
    (hL₁ : ∀ q ∈ L₁, q.IsHomogeneous 1 ∧ q ≠ 0 ∧ ¬ Associated q p)
    (hL₂ : ∀ q ∈ L₂, q.IsHomogeneous 1 ∧ q ≠ 0 ∧ ¬ Associated q p)
    (heq : MvPolynomial.C c₁ * p ^ a₁ * L₁.prod = MvPolynomial.C c₂ * p ^ a₂ * L₂.prod) :
    a₁ = a₂ := by
  have hp_prime : Prime p := mvPolynomial_prime_of_totalDegree_one (hp1.totalDegree hp0)
  have hkill : ∀ {c₁' c₂' : F} {d : ℕ} {A B : List (MvPolynomial (Fin 7) F)},
      c₁' ≠ 0 → (∀ q ∈ A, q.IsHomogeneous 1 ∧ q ≠ 0 ∧ ¬ Associated q p) →
      MvPolynomial.C c₁' * A.prod = p ^ (d + 1) * (MvPolynomial.C c₂' * B.prod) → False := by
    intro c₁' c₂' d A B hc₁' hA hAB
    have hdvd : p ∣ MvPolynomial.C c₁' * A.prod := by
      refine ⟨p ^ d * (MvPolynomial.C c₂' * B.prod), ?_⟩
      rw [hAB, pow_succ']; ring
    rcases hp_prime.dvd_or_dvd hdvd with hC | hAp
    · exact hc₁' (prime_dvd_C_eq_zero hp1 hp0 hC)
    · obtain ⟨q, hqA, hpq⟩ := prime_dvd_list_prod hp_prime hAp
      obtain ⟨hq1, hq0, hqn⟩ := hA q hqA
      have hqp : Prime q := mvPolynomial_prime_of_totalDegree_one (hq1.totalDegree hq0)
      obtain ⟨r, hqr⟩ := hpq
      rcases hqp.irreducible.isUnit_or_isUnit hqr with hpu | hru
      · exact hp_prime.not_isUnit hpu
      · obtain ⟨uc, huc⟩ := hru
        exact hqn (Associated.symm ⟨uc, by rw [hqr, huc]⟩)
  rcases Nat.lt_trichotomy a₁ a₂ with hlt | heq_a | hgt
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hmul : p ^ a₁ * (MvPolynomial.C c₁ * L₁.prod) =
        p ^ a₁ * (p ^ (d + 1) * (MvPolynomial.C c₂ * L₂.prod)) := by
      calc p ^ a₁ * (MvPolynomial.C c₁ * L₁.prod)
          = MvPolynomial.C c₁ * p ^ a₁ * L₁.prod := by ring
        _ = MvPolynomial.C c₂ * p ^ (a₁ + (d + 1)) * L₂.prod := heq
        _ = p ^ a₁ * (p ^ (d + 1) * (MvPolynomial.C c₂ * L₂.prod)) := by rw [pow_add]; ring
    exact hkill hc₁ hL₁ (mul_left_cancel₀ (pow_ne_zero a₁ hp0) hmul)
  · exact heq_a
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hmul : p ^ a₂ * (MvPolynomial.C c₂ * L₂.prod) =
        p ^ a₂ * (p ^ (d + 1) * (MvPolynomial.C c₁ * L₁.prod)) := by
      calc p ^ a₂ * (MvPolynomial.C c₂ * L₂.prod)
          = MvPolynomial.C c₂ * p ^ a₂ * L₂.prod := by ring
        _ = MvPolynomial.C c₁ * p ^ (a₂ + (d + 1)) * L₁.prod := heq.symm
        _ = p ^ a₂ * (p ^ (d + 1) * (MvPolynomial.C c₁ * L₁.prod)) := by rw [pow_add]; ring
    exact hkill hc₂ hL₂ (mul_left_cancel₀ (pow_ne_zero a₂ hp0) hmul)

private lemma factor_list_decomp_xy {F : Type*} [Field F]
    (M₀ : List (MvPolynomial (Fin 7) F)) (hM₀ : ∀ ℓ ∈ M₀, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0)
    (L : List (MvPolynomial (Fin 7) F)) (hL_ne : ∀ u ∈ L, u ≠ 0)
    (hL_deg2 : ∀ u ∈ L, u.totalDegree ≤ 2)
    (hL_xy : ∀ u ∈ L, u.totalDegree = 2 → ∃ α : F, α ≠ 0 ∧
      MvPolynomial.homogeneousComponent 2 u = α • (MvPolynomial.X 0 * MvPolynomial.X 1))
    (hL_dvd : ∀ u ∈ L, u.totalDegree = 1 → ∃ ℓ ∈ M₀, Associated (MvPolynomial.homogeneousComponent 1 u) ℓ) :
    ∃ (c : F) (ps : List (MvPolynomial (Fin 7) F × F)) (xs ys : List F)
      (os : List (MvPolynomial (Fin 7) F × F)),
      c ≠ 0 ∧
      (∀ pr ∈ ps, pr.1.IsHomogeneous 1) ∧
      (∀ q ∈ os, q.1 ∈ M₀ ∧ q.1.IsHomogeneous 1 ∧ q.1 ≠ 0 ∧
        ¬ Associated q.1 (MvPolynomial.X 0) ∧ ¬ Associated q.1 (MvPolynomial.X 1)) ∧
      ((∀ u ∈ L, u.totalDegree ≤ 1) → ps = []) ∧
      L.prod = MvPolynomial.C c *
        (ps.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
        (xs.map fun α => MvPolynomial.X 0 + MvPolynomial.C α).prod *
        (ys.map fun β => MvPolynomial.X 1 + MvPolynomial.C β).prod *
        (os.map fun q => q.1 + MvPolynomial.C q.2).prod := by
  classical
  induction L with
  | nil => exact ⟨1, [], [], [], [], one_ne_zero, by simp, by simp, fun _ => rfl, by simp⟩
  | cons u L ih =>
    have hu0 : u ≠ 0 := hL_ne u (by simp)
    have hu2 : u.totalDegree ≤ 2 := hL_deg2 u (by simp)
    obtain ⟨c, ps, xs, ys, os, hc0, hps, hos, hps_nil, hprod⟩ :=
      ih (fun w hw => hL_ne w (by simp [hw])) (fun w hw => hL_deg2 w (by simp [hw]))
        (fun w hw h2 => hL_xy w (by simp [hw]) h2) (fun w hw h1 => hL_dvd w (by simp [hw]) h1)
    rcases Nat.lt_trichotomy u.totalDegree 1 with h0 | h1 | hgt1
    · have hu_d0 : u.totalDegree = 0 := by omega
      have huC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_d0
      have huc0 : u.coeff 0 ≠ 0 := fun h0' => hu0 (by rw [huC, h0', map_zero])
      refine ⟨u.coeff 0 * c, ps, xs, ys, os, mul_ne_zero huc0 hc0, hps, hos,
        fun h1' => hps_nil fun w hw => h1' w (by simp [hw]), ?_⟩
      rw [List.prod_cons, hprod]; nth_rw 1 [huC]; rw [map_mul]; ring
    · let c0 : F := u.coeff 0
      have hu_sum : u = MvPolynomial.homogeneousComponent 1 u + MvPolynomial.C c0 := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent u, h1, Finset.sum_range_succ,
          Finset.range_one, Finset.sum_singleton, MvPolynomial.homogeneousComponent_zero]
        ring
      obtain ⟨ℓ, hℓM₀, hass⟩ := hL_dvd u (by simp) h1
      obtain ⟨hℓ1, hℓ0⟩ := hM₀ ℓ hℓM₀
      obtain ⟨γ, hγ0, hγ⟩ := associated_of_isHomogeneous_one_iff.mp hass.symm
      by_cases hx0 : Associated ℓ (MvPolynomial.X 0)
      · obtain ⟨δ, hδ0, hδ⟩ := associated_of_isHomogeneous_one_iff.mp hx0.symm
        let μ : F := γ * δ
        have hμ0 : μ ≠ 0 := mul_ne_zero hγ0 hδ0
        have hu_fac : u = MvPolynomial.C μ * (MvPolynomial.X 0 + MvPolynomial.C (μ⁻¹ * c0)) := by
          calc u = MvPolynomial.homogeneousComponent 1 u + MvPolynomial.C c0 := hu_sum
            _ = MvPolynomial.C μ * MvPolynomial.X 0 + MvPolynomial.C μ * MvPolynomial.C (μ⁻¹ * c0) := by
                rw [hγ, hδ, ← map_mul, mul_inv_cancel_left₀ hμ0]
                simp only [μ, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
            _ = MvPolynomial.C μ * (MvPolynomial.X 0 + MvPolynomial.C (μ⁻¹ * c0)) := by ring
        refine ⟨μ * c, ps, (μ⁻¹ * c0) :: xs, ys, os, mul_ne_zero hμ0 hc0, hps, hos,
          fun h1' => hps_nil fun w hw => h1' w (by simp [hw]), ?_⟩
        conv_lhs => rw [List.prod_cons, hprod, hu_fac]
        rw [List.map_cons, List.prod_cons]; simp only [map_mul]; ring
      · by_cases hx1 : Associated ℓ (MvPolynomial.X 1)
        · obtain ⟨δ, hδ0, hδ⟩ := associated_of_isHomogeneous_one_iff.mp hx1.symm
          let μ : F := γ * δ
          have hμ0 : μ ≠ 0 := mul_ne_zero hγ0 hδ0
          have hu_fac : u = MvPolynomial.C μ * (MvPolynomial.X 1 + MvPolynomial.C (μ⁻¹ * c0)) := by
            calc u = MvPolynomial.homogeneousComponent 1 u + MvPolynomial.C c0 := hu_sum
              _ = MvPolynomial.C μ * MvPolynomial.X 1 + MvPolynomial.C μ * MvPolynomial.C (μ⁻¹ * c0) := by
                  rw [hγ, hδ, ← map_mul, mul_inv_cancel_left₀ hμ0]
                  simp only [μ, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
              _ = MvPolynomial.C μ * (MvPolynomial.X 1 + MvPolynomial.C (μ⁻¹ * c0)) := by ring
          refine ⟨μ * c, ps, xs, (μ⁻¹ * c0) :: ys, os, mul_ne_zero hμ0 hc0, hps, hos,
            fun h1' => hps_nil fun w hw => h1' w (by simp [hw]), ?_⟩
          conv_lhs => rw [List.prod_cons, hprod, hu_fac]
          rw [List.map_cons, List.prod_cons]; simp only [map_mul]; ring
        · have hu_fac : u = MvPolynomial.C γ * (ℓ + MvPolynomial.C (γ⁻¹ * c0)) := by
            calc u = MvPolynomial.homogeneousComponent 1 u + MvPolynomial.C c0 := hu_sum
              _ = MvPolynomial.C γ * ℓ + MvPolynomial.C γ * MvPolynomial.C (γ⁻¹ * c0) := by
                  rw [hγ, ← map_mul, mul_inv_cancel_left₀ hγ0]
                  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
              _ = MvPolynomial.C γ * (ℓ + MvPolynomial.C (γ⁻¹ * c0)) := by ring
          refine ⟨γ * c, ps, xs, ys, (ℓ, γ⁻¹ * c0) :: os, mul_ne_zero hγ0 hc0, hps, ?_,
            fun h1' => hps_nil fun w hw => h1' w (by simp [hw]), ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hqo
            · exact ⟨hℓM₀, hℓ1, hℓ0, hx0, hx1⟩
            · exact hos q hqo
          · conv_lhs => rw [List.prod_cons, hprod, hu_fac]
            rw [List.map_cons, List.prod_cons]; simp only [map_mul]; ring
    · have hu_d2 : u.totalDegree = 2 := by omega
      obtain ⟨α, hα0, hα⟩ := hL_xy u (by simp) hu_d2
      let c0 : F := u.coeff 0
      let h1u : MvPolynomial (Fin 7) F := MvPolynomial.homogeneousComponent 1 u
      have hu_sum : u = MvPolynomial.homogeneousComponent 2 u + h1u + MvPolynomial.C c0 := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent u, hu_d2, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, MvPolynomial.homogeneousComponent_zero]
        dsimp only [h1u]; ring
      have hu_fac : u = MvPolynomial.C α * (MvPolynomial.X 0 * MvPolynomial.X 1 +
          α⁻¹ • h1u + MvPolynomial.C (α⁻¹ * c0)) := by
        calc u = MvPolynomial.homogeneousComponent 2 u + h1u + MvPolynomial.C c0 := hu_sum
          _ = MvPolynomial.C α * (MvPolynomial.X 0 * MvPolynomial.X 1) +
              (MvPolynomial.C α * MvPolynomial.C α⁻¹) * h1u +
              MvPolynomial.C α * MvPolynomial.C (α⁻¹ * c0) := by
              rw [hα]
              simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul,
                mul_inv_cancel₀ hα0, mul_inv_cancel_left₀ hα0, map_one, one_mul]
          _ = MvPolynomial.C α * (MvPolynomial.X 0 * MvPolynomial.X 1 +
              α⁻¹ • h1u + MvPolynomial.C (α⁻¹ * c0)) := by
              simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
      refine ⟨α * c, (α⁻¹ • h1u, α⁻¹ * c0) :: ps, xs, ys, os,
        mul_ne_zero hα0 hc0, ?_, hos, fun h1' => by have := h1' u (by simp); omega, ?_⟩
      · intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpp
        · exact isHomogeneous_smul _ (MvPolynomial.homogeneousComponent_isHomogeneous 1 u)
        · exact hps pr hpp
      · conv_lhs => rw [List.prod_cons, hprod, hu_fac]
        rw [List.map_cons, List.prod_cons]; simp only [map_mul]; ring

private lemma pair_xs_ys_canonical {F : Type*} [CommRing F]
    (xs ys : List F) :
    ∃ (zp : List (MvPolynomial (Fin 7) F × F)) (ex : List F),
      zp.length = min xs.length ys.length ∧
      ex.length = xs.length + ys.length - 2 * min xs.length ys.length ∧
      (∀ pr ∈ zp, pr.1.IsHomogeneous 1) ∧
      (∀ pr ∈ zp, evalXY0 F pr.1 = 0) ∧
      (xs.map fun α => MvPolynomial.X 0 + MvPolynomial.C α).prod *
        (ys.map fun β => MvPolynomial.X 1 + MvPolynomial.C β).prod =
        (zp.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
          (ex.map fun γ => (if xs.length ≤ ys.length then MvPolynomial.X 1 else MvPolynomial.X 0) +
            MvPolynomial.C γ).prod := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨[], ys, by simp, by simp, by simp, by simp, ?_⟩
    simp
  | cons α xs ih =>
    cases ys with
    | nil =>
      refine ⟨[], α :: xs, by simp, by simp, by simp, by simp, ?_⟩
      simp
    | cons β ys =>
      obtain ⟨zp, ex, hzp_len, hex_len, hzp_hom, hzp_eval, hprod⟩ := ih ys
      have hle_iff : (α :: xs).length ≤ (β :: ys).length ↔ xs.length ≤ ys.length := by simp
      refine ⟨(β • MvPolynomial.X 0 + α • MvPolynomial.X 1, α * β) :: zp, ex,
        by simp [hzp_len], by simp [hex_len]; omega, ?_, ?_, ?_⟩
      · intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpm
        · exact (isHomogeneous_smul _ (MvPolynomial.isHomogeneous_X F 0)).add
            (isHomogeneous_smul _ (MvPolynomial.isHomogeneous_X F 1))
        · exact hzp_hom pr hpm
      · intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpm
        · simp [map_add, map_smul, evalXY0_X_0, evalXY0_X_1]
        · exact hzp_eval pr hpm
      · have hpair : (MvPolynomial.X 0 + MvPolynomial.C α) * (MvPolynomial.X 1 + MvPolynomial.C β) =
            (MvPolynomial.X 0 * MvPolynomial.X 1 + (β • MvPolynomial.X 0 + α • MvPolynomial.X 1) +
              MvPolynomial.C (α * β) : MvPolynomial (Fin 7) F) := by
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
        simp only [hle_iff]
        calc ((α :: xs).map fun α' => (MvPolynomial.X (0 : Fin 7) : MvPolynomial (Fin 7) F) + MvPolynomial.C α').prod *
              ((β :: ys).map fun β' => (MvPolynomial.X (1 : Fin 7) : MvPolynomial (Fin 7) F) + MvPolynomial.C β').prod
            = ((MvPolynomial.X 0 + MvPolynomial.C α) * (MvPolynomial.X 1 + MvPolynomial.C β)) *
                ((xs.map fun α' => MvPolynomial.X 0 + MvPolynomial.C α').prod *
                  (ys.map fun β' => MvPolynomial.X 1 + MvPolynomial.C β').prod) := by
              simp only [List.map_cons, List.prod_cons]; ring
          _ = ((MvPolynomial.X 0 * MvPolynomial.X 1 + (β • MvPolynomial.X 0 + α • MvPolynomial.X 1) +
                  MvPolynomial.C (α * β)) *
                ((zp.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
                  (ex.map fun γ => (if xs.length ≤ ys.length then MvPolynomial.X 1 else MvPolynomial.X 0) +
                    MvPolynomial.C γ).prod)) := by rw [hpair, hprod]
          _ = (((β • MvPolynomial.X 0 + α • MvPolynomial.X 1, α * β) :: zp).map
                  fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
                (ex.map fun γ => (if xs.length ≤ ys.length then MvPolynomial.X 1 else MvPolynomial.X 0) +
                  MvPolynomial.C γ).prod := by
              simp only [List.map_cons, List.prod_cons]; ring

private lemma orbit3a_d3_close {F : Type*} [Field F]
    {r : Fin 5 → F} {i_top : Fin 5} {P : Fin 5 → MvPolynomial (Fin 7) F}
    {c_top : F} {l₀ : MvPolynomial (Fin 7) F} (hl₀ : l₀.IsHomogeneous 1)
    {L_fn : Fin 5 → MvPolynomial (Fin 7) F} {d_fn a_fn : Fin 5 → F}
    (hL_hom : ∀ k, r k ≠ 0 → (L_fn k).IsHomogeneous 1)
    (hPk : ∀ k, r k ≠ 0 → P k = MvPolynomial.C c_top *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn k + MvPolynomial.C (d_fn k)) * (l₀ + MvPolynomial.C (a_fn k)))
    (hT2 : ∃ α₂ : F, orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) })
    (hr_top : r i_top = 1) : False := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  have hhom2 : ∀ (L : MvPolynomial (Fin 7) F) (d a : F), L.IsHomogeneous 1 →
      MvPolynomial.homogeneousComponent 2 ((xy + L + MvPolynomial.C d) * (l₀ + MvPolynomial.C a)) =
        a • xy + L * l₀ := by
    intro L d a hL
    have hsp : (xy + L + MvPolynomial.C d) * (l₀ + MvPolynomial.C a) =
        xy * l₀ + (a • xy + L * l₀) + (a • L + d • l₀) + MvPolynomial.C (d * a) := by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
    have hm := fun (n : ℕ) {p : MvPolynomial (Fin 7) F} (hp : p.IsHomogeneous n) (hn : (2 : ℕ) ≠ n) =>
      (MvPolynomial.homogeneousComponent_of_mem hp).trans (ite_eq_right hn)
    rw [hsp, map_add, map_add, map_add, hm 3 (hxy.mul hl₀) (by decide), zero_add,
      MvPolynomial.homogeneousComponent_eq_self ((isHomogeneous_smul a hxy).add (hL.mul hl₀)),
      hm 1 ((isHomogeneous_smul a hL).add (isHomogeneous_smul d hl₀)) (by decide), add_zero,
      hm 0 (MvPolynomial.isHomogeneous_C (Fin 7) (d * a)) (by decide), add_zero]
  obtain ⟨α₂, hα₂⟩ := hT2
  have hCsmul : ∀ x : MvPolynomial (Fin 7) F,
      MvPolynomial.homogeneousComponent 2 (MvPolynomial.C c_top * x) =
        c_top • MvPolynomial.homogeneousComponent 2 x := fun x => by
    rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul]
  refine orbit3a_T2_not_xy_plus_mul_line l₀ hl₀ (fun q hq => ?_) α₂ hα₂
  obtain ⟨k, hrk, rfl⟩ := hq
  refine ⟨c_top * (a_fn k - a_fn i_top), c_top • (L_fn k - L_fn i_top),
    isHomogeneous_smul _ ((hL_hom k hrk).sub (hL_hom i_top hr_itop_ne)), ?_⟩
  rw [map_sub, hPk k hrk, hPk i_top hr_itop_ne, mul_assoc, mul_assoc, hCsmul, hCsmul,
    hhom2 _ _ _ (hL_hom k hrk), hhom2 _ _ _ (hL_hom i_top hr_itop_ne)]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_mul]; ring

private lemma orbit3a_d4_31_close {F : Type*} [Field F]
    {r : Fin 5 → F} {i_top : Fin 5} {P : Fin 5 → MvPolynomial (Fin 7) F}
    {c_top : F} {u_ex : MvPolynomial (Fin 7) F} (hu_ex : u_ex.IsHomogeneous 1)
    {L_fn : Fin 5 → MvPolynomial (Fin 7) F} {d_fn α_fn β_fn : Fin 5 → F}
    (hL_hom : ∀ k, r k ≠ 0 → (L_fn k).IsHomogeneous 1)
    (hPk : ∀ k, r k ≠ 0 → P k = MvPolynomial.C c_top *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn k + MvPolynomial.C (d_fn k)) *
      (u_ex + MvPolynomial.C (α_fn k)) * (u_ex + MvPolynomial.C (β_fn k)))
    (hT2 : ∃ α₂ : F, orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) })
    (hr_top : r i_top = 1) : False := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  have hhom2 : ∀ (L : MvPolynomial (Fin 7) F) (d α β : F), L.IsHomogeneous 1 →
      MvPolynomial.homogeneousComponent 2
        ((xy + L + MvPolynomial.C d) * (u_ex + MvPolynomial.C α) * (u_ex + MvPolynomial.C β)) =
        (α * β) • xy + ((α + β) • L + d • u_ex) * u_ex := by
    intro L d α β hL
    have hsp : (xy + L + MvPolynomial.C d) * (u_ex + MvPolynomial.C α) * (u_ex + MvPolynomial.C β) =
        xy * (u_ex * u_ex) + ((α + β) • (xy * u_ex) + L * (u_ex * u_ex)) +
        ((α * β) • xy + ((α + β) • L + d • u_ex) * u_ex) +
        ((α * β) • L + (d * (α + β)) • u_ex) + MvPolynomial.C (d * (α * β)) := by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_add]; ring
    have hm := fun (n : ℕ) {p : MvPolynomial (Fin 7) F} (hp : p.IsHomogeneous n) (hn : (2 : ℕ) ≠ n) =>
      (MvPolynomial.homogeneousComponent_of_mem hp).trans (ite_eq_right hn)
    rw [hsp, map_add, map_add, map_add, map_add,
      hm 4 (hxy.mul (hu_ex.mul hu_ex)) (by decide), zero_add,
      hm 3 ((isHomogeneous_smul _ (hxy.mul hu_ex)).add (hL.mul (hu_ex.mul hu_ex))) (by decide), zero_add,
      MvPolynomial.homogeneousComponent_eq_self ((isHomogeneous_smul _ hxy).add
        (((isHomogeneous_smul _ hL).add (isHomogeneous_smul _ hu_ex)).mul hu_ex)),
      hm 1 ((isHomogeneous_smul _ hL).add (isHomogeneous_smul _ hu_ex)) (by decide), add_zero,
      hm 0 (MvPolynomial.isHomogeneous_C (Fin 7) _) (by decide), add_zero]
  obtain ⟨α₂, hα₂⟩ := hT2
  have hCsmul : ∀ x : MvPolynomial (Fin 7) F,
      MvPolynomial.homogeneousComponent 2 (MvPolynomial.C c_top * x) =
        c_top • MvPolynomial.homogeneousComponent 2 x := fun x => by
    rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul]
  refine orbit3a_T2_not_xy_plus_mul_line u_ex hu_ex (fun q hq => ?_) α₂ hα₂
  obtain ⟨k, hrk, rfl⟩ := hq
  refine ⟨c_top * (α_fn k * β_fn k - α_fn i_top * β_fn i_top),
    c_top • (((α_fn k + β_fn k) • L_fn k + d_fn k • u_ex) -
      ((α_fn i_top + β_fn i_top) • L_fn i_top + d_fn i_top • u_ex)),
    isHomogeneous_smul _ (((isHomogeneous_smul _ (hL_hom k hrk)).add (isHomogeneous_smul _ hu_ex)).sub
      ((isHomogeneous_smul _ (hL_hom i_top hr_itop_ne)).add (isHomogeneous_smul _ hu_ex))), ?_⟩
  rw [map_sub, hPk k hrk, hPk i_top hr_itop_ne, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    ← mul_assoc (MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn k + MvPolynomial.C (d_fn k)),
    ← mul_assoc (MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn i_top + MvPolynomial.C (d_fn i_top)),
    hCsmul, hCsmul, hhom2 _ _ _ _ (hL_hom k hrk), hhom2 _ _ _ _ (hL_hom i_top hr_itop_ne)]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_add, map_mul]; ring

/-- **Characteristic-2 branch of subcase `D = 4`, `(v_x, v_y) = (2, 2)` on Orbit 3a** (Lemma 6.2(2) in
    the paper; the argument is valid in every characteristic). By `d4_m_other_0_22_diff_prod`,
    `hom₂(P_k - P_top) ∈ F·xy + F·(L_{k,1} - L_{top,1})(L_{k,2} - L_{top,1})`, so the four coordinate
    targets lie in the span of `xy` and at most four further products of linear forms, i.e. of at
    most five products, contradicting `orbit3aCoord_c2_ge_six`. -/
private lemma orbit3a_d4_22_close_char_two {F : Type*} [Field F]
    {r : Fin 5 → F} {i_top : Fin 5} (hr_top : r i_top = 1)
    {P : Fin 5 → MvPolynomial (Fin 7) F} {c_top : F} (hc_top : c_top ≠ 0)
    {L1 L2 : Fin 5 → MvPolynomial (Fin 7) F} {d1 d2 : Fin 5 → F}
    (hL1 : ∀ k, r k ≠ 0 → (L1 k).IsHomogeneous 1) (hL2 : ∀ k, r k ≠ 0 → (L2 k).IsHomogeneous 1)
    (hPk : ∀ k, r k ≠ 0 → P k = MvPolynomial.C c_top *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L1 k + MvPolynomial.C (d1 k)) *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L2 k + MvPolynomial.C (d2 k)))
    (hP_diff : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (P k₁ - P k₂).totalDegree ≤ 2)
    (hcoord_span : ∀ j : Fin 4, ∃ γ : F, orbit3aCoordFun F j - γ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) }) :
    False := by
  classical
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  have hdiff_eq : ∀ k, r k ≠ 0 →
      MvPolynomial.homogeneousComponent 2 (P k - P i_top) =
        (c_top * (d1 k + d2 k - d1 i_top - d2 i_top)) • xy +
          c_top • ((L1 k - L1 i_top) * (L2 k - L1 i_top)) := by
    intro k hrk
    let inner : MvPolynomial (Fin 7) F :=
      (xy + L1 k + MvPolynomial.C (d1 k)) * (xy + L2 k + MvPolynomial.C (d2 k)) -
      (xy + L1 i_top + MvPolynomial.C (d1 i_top)) * (xy + L2 i_top + MvPolynomial.C (d2 i_top))
    have hsub_eq : P k - P i_top = MvPolynomial.C c_top * inner := by
      rw [hPk k hrk, hPk i_top hr_itop_ne]; dsimp only [inner, xy]; ring
    have hdeg_le : inner.totalDegree ≤ 2 := by
      by_cases hi0 : inner = 0
      · simp [hi0]
      · have hm := totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_top) hi0
        rw [← hsub_eq, MvPolynomial.totalDegree_C, zero_add] at hm
        rw [← hm]
        exact hP_diff k i_top hrk hr_itop_ne
    have h_in := d4_m_other_0_22_diff_prod (hL1 k hrk) (hL2 k hrk) (hL1 i_top hr_itop_ne)
      (hL2 i_top hr_itop_ne) hdeg_le
    rw [hsub_eq, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, h_in]
    simp only [smul_add, smul_smul]
    rfl
  let ℓ : Fin 5 → MvPolynomial (Fin 7) F := Fin.cons (MvPolynomial.X 0)
    fun a => if r (i_top.succAbove a) = 0 then 0 else L1 (i_top.succAbove a) - L1 i_top
  let m : Fin 5 → MvPolynomial (Fin 7) F := Fin.cons (MvPolynomial.X 1)
    fun a => if r (i_top.succAbove a) = 0 then 0 else L2 (i_top.succAbove a) - L1 i_top
  have hℓm : ∀ p : Fin 5, (ℓ p).IsHomogeneous 1 ∧ (m p).IsHomogeneous 1 := fun p => by
    refine Fin.cases ?_ (fun a => ?_) p
    · exact ⟨MvPolynomial.isHomogeneous_X F 0, MvPolynomial.isHomogeneous_X F 1⟩
    · simp only [ℓ, m, Fin.cons_succ]
      split_ifs with h0
      · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _⟩
      · exact ⟨(hL1 _ h0).sub (hL1 i_top hr_itop_ne), (hL2 _ h0).sub (hL1 i_top hr_itop_ne)⟩
  have hxy_mem : xy ∈ Submodule.span F (Set.range fun p => ℓ p * m p) :=
    Submodule.subset_span ⟨0, by simp [ℓ, m, xy]⟩
  have hprod_mem : ∀ k : Fin 5, r k ≠ 0 → k ≠ i_top →
      (L1 k - L1 i_top) * (L2 k - L1 i_top) ∈ Submodule.span F (Set.range fun p => ℓ p * m p) := by
    intro k hrk hne
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
    refine Submodule.subset_span ⟨a.succ, ?_⟩
    simp [ℓ, m, ha, hrk]
  refine orbit3aCoord_c2_ge_six ℓ m hℓm (fun j => ?_)
  obtain ⟨γ, hγ⟩ := hcoord_span j
  have hsub_mem : orbit3aCoordFun F j - γ • xy ∈ Submodule.span F (Set.range fun p => ℓ p * m p) := by
    refine Submodule.span_le.mpr ?_ hγ
    rintro _ ⟨k, hrk, rfl⟩
    by_cases hk : k = i_top
    · subst hk; simp
    · rw [hdiff_eq k hrk]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxy_mem)
        (Submodule.smul_mem _ _ (hprod_mem k hrk hk))
  simpa [sub_add_cancel] using Submodule.add_mem _ hsub_mem (Submodule.smul_mem _ γ hxy_mem)

private lemma orbit3a_d4_22_close {F : Type*} [Field F]
    {r : Fin 5 → F} {i_top : Fin 5} (hr_top : r i_top = 1)
    {P : Fin 5 → MvPolynomial (Fin 7) F} {c_top : F} (hc_top : c_top ≠ 0)
    {L1 L2 : Fin 5 → MvPolynomial (Fin 7) F} {d1 d2 : Fin 5 → F}
    (hL1 : ∀ k, r k ≠ 0 → (L1 k).IsHomogeneous 1) (hL2 : ∀ k, r k ≠ 0 → (L2 k).IsHomogeneous 1)
    (hPk : ∀ k, r k ≠ 0 → P k = MvPolynomial.C c_top *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L1 k + MvPolynomial.C (d1 k)) *
      (MvPolynomial.X 0 * MvPolynomial.X 1 + L2 k + MvPolynomial.C (d2 k)))
    (hP_diff : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (P k₁ - P k₂).totalDegree ≤ 2)
    (hcoord_span : ∀ j : Fin 4, ∃ γ : F, orbit3aCoordFun F j - γ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) })
    (hxy_L01 : (∀ k : Fin 5, r k ≠ 0) → ∀ k : Fin 5, (k = 0 ∨ k = 1) →
      evalXY0 F (L1 k) = 0 ∧ evalXY0 F (L2 k) = 0) : False := by
  classical
  -- Split point (paper, Theorem 6.3, subcase `D = 4`, `(v_x, v_y) = (2, 2)`).
  by_cases h2 : (2 : F) = 0
  · -- characteristic 2: Lemma 6.2
    exact orbit3a_d4_22_close_char_two hr_top hc_top hL1 hL2 hPk hP_diff hcoord_span
  -- characteristic ≠ 2: the original splitting `L_{k,i} = ½ S_L ± δ_k`
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  let u_fn : Fin 5 → MvPolynomial (Fin 7) F := fun k => (2 : F)⁻¹ • (L1 k - L2 k)
  have hu_hom : ∀ k, r k ≠ 0 → (u_fn k).IsHomogeneous 1 := fun k hrk =>
    isHomogeneous_smul _ ((hL1 k hrk).sub (hL2 k hrk))
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  have hdiff_eq : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 →
      MvPolynomial.homogeneousComponent 2 (P k₁ - P k₂) =
        (c_top * (d1 k₁ + d2 k₁ - d1 k₂ - d2 k₂)) • xy -
          c_top • (u_fn k₁ * u_fn k₁) + c_top • (u_fn k₂ * u_fn k₂) := by
    intro k₁ k₂ hr1 hr2
    let inner : MvPolynomial (Fin 7) F :=
      (xy + L1 k₁ + MvPolynomial.C (d1 k₁)) * (xy + L2 k₁ + MvPolynomial.C (d2 k₁)) -
      (xy + L1 k₂ + MvPolynomial.C (d1 k₂)) * (xy + L2 k₂ + MvPolynomial.C (d2 k₂))
    have hsub_eq : P k₁ - P k₂ = MvPolynomial.C c_top * inner := by
      rw [hPk k₁ hr1, hPk k₂ hr2]; dsimp only [inner, xy]; ring
    have hdeg_le : inner.totalDegree ≤ 2 := by
      by_cases hi0 : inner = 0
      · simp [hi0]
      · have hm := totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_top) hi0
        rw [← hsub_eq, MvPolynomial.totalDegree_C, zero_add] at hm
        rw [← hm]
        exact hP_diff k₁ k₂ hr1 hr2
    have h2_in := d4_m_other_0_22_diff h2 (hL1 k₁ hr1) (hL2 k₁ hr1) (hL1 k₂ hr2) (hL2 k₂ hr2) hdeg_le
    rw [hsub_eq, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, h2_in]
    simp only [u_fn, smul_sub, smul_smul]; abel
  by_cases hL_empty : ∀ k : Fin 5, r k ≠ 0
  · have hu01 : ∀ k : Fin 5, (k = 0 ∨ k = 1) → evalXY0 F (u_fn k) = 0 := fun k hk => by
      obtain ⟨h1, h2'⟩ := hxy_L01 hL_empty k hk
      simp [u_fn, map_smul, map_sub, h1, h2']
    let b : Fin 3 → MvPolynomial (Fin 5) F :=
      ![evalXY0 F (u_fn 2), evalXY0 F (u_fn 3), evalXY0 F (u_fn 4)]
    have hb : ∀ a : Fin 3, (b a).IsHomogeneous 1 := fun a => by
      fin_cases a <;> exact evalXY0_isHomogeneous (hu_hom _ (hL_empty _))
    have hev_m0 : ∀ m : Fin 5, evalXY0 F (MvPolynomial.homogeneousComponent 2 (P m - P 0)) ∈
        Submodule.span F (Set.range fun p : Fin 3 × Fin 3 => b p.1 * b p.2) := fun m => by
      rw [hdiff_eq m 0 (hL_empty m) (hL_empty 0)]
      have hev_xy : evalXY0 F xy = 0 := by simp [xy, evalXY0_X_0]
      simp only [map_add, map_sub, map_smul, map_mul, hev_xy, hu01 0 (Or.inl rfl),
        zero_mul, smul_zero, add_zero, zero_sub]
      fin_cases m
      · simp [hu01 0 (Or.inl rfl)]
      · simp [hu01 1 (Or.inr rfl)]
      · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨((0 : Fin 3), (0 : Fin 3)), rfl⟩))
      · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨((1 : Fin 3), (1 : Fin 3)), rfl⟩))
      · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨((2 : Fin 3), (2 : Fin 3)), rfl⟩))
    obtain ⟨γ₂, hγ₂⟩ := hcoord_span 2
    have hmap := Submodule.mem_map_of_mem (f := (evalXY0 F).toLinearMap) hγ₂
    dsimp only [AlgHom.toLinearMap_apply] at hmap
    rw [map_sub, map_smul, show evalXY0 F (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 by
      simp [evalXY0_X_0], smul_zero, sub_zero, Submodule.map_span] at hmap
    refine orbit3a_evalXY0_T2_not_in_span3 b hb (Submodule.span_le.mpr ?_ hmap)
    rintro _ ⟨_, ⟨k, _, rfl⟩, rfl⟩
    have hsplit_p : MvPolynomial.homogeneousComponent 2 (P k - P i_top) =
        MvPolynomial.homogeneousComponent 2 (P k - P 0) -
          MvPolynomial.homogeneousComponent 2 (P i_top - P 0) := by
      rw [← map_sub]; congr 1; ring
    have hmem : evalXY0 F (MvPolynomial.homogeneousComponent 2 (P k - P i_top)) ∈
        Submodule.span F (Set.range fun p : Fin 3 × Fin 3 => b p.1 * b p.2) := by
      rw [hsplit_p, map_sub]
      exact Submodule.sub_mem _ (hev_m0 k) (hev_m0 i_top)
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Or.inr ⟨b i, Submodule.subset_span ⟨i, rfl⟩, b j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  · push Not at hL_empty
    obtain ⟨k_L, hk_L⟩ := hL_empty
    let ℓ : Fin 5 → MvPolynomial (Fin 7) F := Fin.cons (MvPolynomial.X 0)
      fun a => if r (k_L.succAbove a) = 0 then 0 else u_fn (k_L.succAbove a)
    let m : Fin 5 → MvPolynomial (Fin 7) F := Fin.cons (MvPolynomial.X 1)
      fun a => if r (k_L.succAbove a) = 0 then 0 else u_fn (k_L.succAbove a)
    have hℓm : ∀ p : Fin 5, (ℓ p).IsHomogeneous 1 ∧ (m p).IsHomogeneous 1 := fun p => by
      refine Fin.cases ?_ (fun a => ?_) p
      · exact ⟨MvPolynomial.isHomogeneous_X F 0, MvPolynomial.isHomogeneous_X F 1⟩
      · simp only [ℓ, m, Fin.cons_succ]
        split_ifs with h0
        · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _⟩
        · exact ⟨hu_hom _ h0, hu_hom _ h0⟩
    have hsq_mem : ∀ k : Fin 5, r k ≠ 0 → u_fn k * u_fn k ∈ Submodule.span F (Set.range fun p => ℓ p * m p) := by
      intro k hrk
      have hne : k ≠ k_L := fun h => hrk (h ▸ hk_L)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
      refine Submodule.subset_span ⟨a.succ, ?_⟩
      simp [ℓ, m, ha, hrk]
    refine orbit3aCoord_c2_ge_six ℓ m hℓm (fun j => ?_)
    obtain ⟨γ, hγ⟩ := hcoord_span j
    have hsub_mem : orbit3aCoordFun F j - γ • xy ∈ Submodule.span F (Set.range fun p => ℓ p * m p) := by
      refine Submodule.span_le.mpr ?_ hγ
      rintro _ ⟨k, hrk, rfl⟩
      rw [hdiff_eq k i_top hrk hr_itop_ne]
      refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ (hsq_mem k hrk))) (Submodule.smul_mem _ _ (hsq_mem i_top hr_itop_ne))
      exact Submodule.subset_span ⟨0, by simp [ℓ, m, xy]⟩
    have hxy_mem : γ • xy ∈ Submodule.span F (Set.range fun p => ℓ p * m p) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp [ℓ, m, xy]⟩)
    simpa [sub_add_cancel] using Submodule.add_mem _ hsub_mem hxy_mem

private lemma quad_list_top {F : Type*} [Field F]
    (ps : List (MvPolynomial (Fin 7) F × F)) (hps : ∀ pr ∈ ps, pr.1.IsHomogeneous 1) :
    (ps.map fun pr : MvPolynomial (Fin 7) F × F =>
        MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod.totalDegree =
      2 * ps.length ∧
    MvPolynomial.homogeneousComponent (2 * ps.length)
      (ps.map fun pr : MvPolynomial (Fin 7) F × F =>
        MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod =
        MvPolynomial.X 0 ^ ps.length * MvPolynomial.X 1 ^ ps.length := by
  let xy : MvPolynomial (Fin 7) F := MvPolynomial.X 0 * MvPolynomial.X 1
  have hxy : xy.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)
  have hxy_ne : xy ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have h1_top : ∀ pr : MvPolynomial (Fin 7) F × F, pr.1.IsHomogeneous 1 →
      (xy + pr.1 + MvPolynomial.C pr.2).totalDegree = 2 ∧
      MvPolynomial.homogeneousComponent 2 (xy + pr.1 + MvPolynomial.C pr.2) = xy := fun pr hpr => by
    have hlow : (pr.1 + MvPolynomial.C pr.2).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le hpr.totalDegree_le (by simp))
    have hdeg : (xy + pr.1 + MvPolynomial.C pr.2).totalDegree = 2 := by
      rw [add_assoc]
      exact (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
        (by rw [hxy.totalDegree hxy_ne]; omega)).trans (hxy.totalDegree hxy_ne)
    have hm := fun (n : ℕ) {p : MvPolynomial (Fin 7) F} (hp : p.IsHomogeneous n) (hn : (2 : ℕ) ≠ n) =>
      (MvPolynomial.homogeneousComponent_of_mem hp).trans (ite_eq_right hn)
    refine ⟨hdeg, ?_⟩
    rw [map_add, map_add, MvPolynomial.homogeneousComponent_eq_self hxy,
      hm 1 hpr (by decide), hm 0 (MvPolynomial.isHomogeneous_C (Fin 7) pr.2) (by decide), add_zero, add_zero]
  induction ps with
  | nil => simp
  | cons pr ps ih =>
    obtain ⟨ih_deg, ih_top⟩ := ih (fun q hq => hps q (by simp [hq]))
    obtain ⟨hpr_deg, hpr_top⟩ := h1_top pr (hps pr (by simp))
    have hne1 : xy + pr.1 + MvPolynomial.C pr.2 ≠ 0 := fun h0 => by simp [h0] at hpr_deg
    have hne2 : (ps.map fun pr => xy + pr.1 + MvPolynomial.C pr.2).prod ≠ 0 :=
      List.prod_ne_zero fun h0 => by
        obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0
        have := (h1_top q (hps q (by simp [hq]))).1
        rw [hq0] at this; simp at this
    have hmul := homogeneousComponent_top_mul (xy + pr.1 + MvPolynomial.C pr.2)
      (ps.map fun pr => xy + pr.1 + MvPolynomial.C pr.2).prod
    rw [hpr_deg, ih_deg, hpr_top, ih_top] at hmul
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, totalDegree_mul_eq hne1 hne2, hpr_deg, ih_deg, List.length_cons]
      omega
    · rw [List.length_cons, show 2 * (ps.length + 1) = 2 + 2 * ps.length by omega]
      simpa only [xy, List.map_cons, List.prod_cons, pow_succ'] using
        (by simpa only [xy, mul_assoc, mul_left_comm, mul_comm] using hmul)

private lemma two_elem_assoc_match {F : Type*} [Field F]
    {c : F} (hc : c ≠ 0) {q₁ q₂ l₁ l₂ : MvPolynomial (Fin 7) F}
    (hq₁ : q₁.IsHomogeneous 1 ∧ q₁ ≠ 0) (hq₂ : q₂.IsHomogeneous 1 ∧ q₂ ≠ 0)
    (hl₁ : l₁.IsHomogeneous 1 ∧ l₁ ≠ 0) (hl₂ : l₂.IsHomogeneous 1 ∧ l₂ ≠ 0)
    (heq : MvPolynomial.C c * (q₁ * q₂) = l₁ * l₂) (a b : F) :
    ∃ a' b' : F, MvPolynomial.C c * (q₁ + MvPolynomial.C a) * (q₂ + MvPolynomial.C b) =
      (l₁ + MvPolynomial.C a') * (l₂ + MvPolynomial.C b') := by
  have hass : Associated [q₁, q₂].prod [l₁, l₂].prod := by
    refine ⟨⟨MvPolynomial.C c, MvPolynomial.C c⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hc, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hc, map_one]⟩, ?_⟩
    simpa [mul_comm] using heq
  have hp : ∀ A : List (MvPolynomial (Fin 7) F), (∀ x ∈ A, x.IsHomogeneous 1 ∧ x ≠ 0) →
      ∀ x ∈ A, Prime x := fun A hA x hx =>
    mvPolynomial_prime_of_totalDegree_one ((hA x hx).1.totalDegree (hA x hx).2)
  obtain ⟨B', hperm, hfa⟩ := associated_list_prod_prime_perm
    (hp [q₁, q₂] fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
    (hp [l₁, l₂] fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) hass
  have hmatch : ∀ {u₁ u₂ : MvPolynomial (Fin 7) F},
      u₁.IsHomogeneous 1 ∧ u₁ ≠ 0 → u₂.IsHomogeneous 1 ∧ u₂ ≠ 0 →
      Associated q₁ u₁ → Associated q₂ u₂ → MvPolynomial.C c * (q₁ * q₂) = u₁ * u₂ →
      ∃ a' b' : F, MvPolynomial.C c * (q₁ + MvPolynomial.C a) * (q₂ + MvPolynomial.C b) =
        (u₁ + MvPolynomial.C a') * (u₂ + MvPolynomial.C b') := by
    intro u₁ u₂ hu₁ hu₂ ha1 ha2 hequ
    obtain ⟨α, hα0, hα⟩ := associated_of_isHomogeneous_one_iff.mp ha1.symm
    obtain ⟨β, hβ0, hβ⟩ := associated_of_isHomogeneous_one_iff.mp ha2.symm
    have hC1 : MvPolynomial.C (c * α * β - 1) * (u₁ * u₂) = 0 := by
      have h1 : MvPolynomial.C c * (q₁ * q₂) = MvPolynomial.C (c * α * β) * (u₁ * u₂) := by
        rw [hα, hβ]; simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
      rw [hequ] at h1
      rw [map_sub, sub_mul, map_one, one_mul, sub_eq_zero]; exact h1.symm
    have hcoeff1 : c * α * β = 1 := by
      have h0 := (mul_eq_zero.mp hC1).resolve_right (mul_ne_zero hu₁.2 hu₂.2)
      exact sub_eq_zero.mp (by simpa using congrArg (MvPolynomial.eval 0) h0)
    refine ⟨α⁻¹ * a, β⁻¹ * b, ?_⟩
    have ha1' : (MvPolynomial.C α * MvPolynomial.C (α⁻¹ * a) : MvPolynomial (Fin 7) F) = MvPolynomial.C a := by
      rw [← map_mul, mul_inv_cancel_left₀ hα0]
    have hb1' : (MvPolynomial.C β * MvPolynomial.C (β⁻¹ * b) : MvPolynomial (Fin 7) F) = MvPolynomial.C b := by
      rw [← map_mul, mul_inv_cancel_left₀ hβ0]
    rw [hα, hβ, ← ha1', ← hb1']
    calc MvPolynomial.C c * (α • u₁ + MvPolynomial.C α * MvPolynomial.C (α⁻¹ * a)) *
            (β • u₂ + MvPolynomial.C β * MvPolynomial.C (β⁻¹ * b))
        = (MvPolynomial.C (c * α * β)) * (u₁ + MvPolynomial.C (α⁻¹ * a)) *
            (u₂ + MvPolynomial.C (β⁻¹ * b)) := by
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
      _ = (u₁ + MvPolynomial.C (α⁻¹ * a)) * (u₂ + MvPolynomial.C (β⁻¹ * b)) := by
          rw [hcoeff1, map_one, one_mul]
  rcases B' with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, bs⟩⟩⟩
  · exfalso; have := hperm.length_eq; simp at this
  · exfalso; have := hperm.length_eq; simp at this
  · have hcases : (b₁ = l₁ ∧ b₂ = l₂) ∨ (b₁ = l₂ ∧ b₂ = l₁) := by
      have hm1 : b₁ ∈ [l₁, l₂] := hperm.mem_iff.mpr (by simp)
      have hm2 : b₂ ∈ [l₁, l₂] := hperm.mem_iff.mpr (by simp)
      by_cases hl12 : l₁ = l₂
      · subst hl12; simp at hm1 hm2; exact Or.inl ⟨hm1, hm2⟩
      · have hnd : [l₁, l₂].Nodup := by simp [hl12]
        have hndB : [b₁, b₂].Nodup := hperm.nodup_iff.mp hnd
        have hbne : b₁ ≠ b₂ := by simp at hndB; exact hndB
        simp at hm1 hm2
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact absurd rfl hbne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hbne
    obtain ⟨ha1, ha2⟩ := by simpa [List.forall₂_cons] using hfa
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmatch hl₁ hl₂ ha1 ha2 heq
    · obtain ⟨b', a', hba⟩ := hmatch hl₂ hl₁ ha1 ha2 (by rw [heq, mul_comm])
      exact ⟨a', b', by rw [hba, mul_comm]⟩
  · exfalso; have := hperm.length_eq; simp at this

private lemma os_to_shifts_of_assoc {F : Type*} [Field F]
    (g : MvPolynomial (Fin 7) F) (os : List (MvPolynomial (Fin 7) F × F))
    (hos : ∀ q ∈ os, Associated q.1 g) :
    ∃ (c_g : F) (as_ : List F),
      c_g ≠ 0 ∧ as_.length = os.length ∧
      (os.map fun q => q.1 + MvPolynomial.C q.2).prod =
        MvPolynomial.C c_g * (as_.map fun a => g + MvPolynomial.C a).prod ∧
      (os.map Prod.fst).prod = MvPolynomial.C c_g * g ^ os.length := by
  induction os with
  | nil => exact ⟨1, [], one_ne_zero, rfl, by simp, by simp⟩
  | cons q os ih =>
    obtain ⟨c_g, as_, hcg0, hlen, hprod, htop⟩ := ih fun x hx => hos x (by simp [hx])
    obtain ⟨α, hα0, hα⟩ := associated_of_isHomogeneous_one_iff.mp (hos q (by simp)).symm
    refine ⟨α * c_g, (α⁻¹ * q.2) :: as_, mul_ne_zero hα0 hcg0, by simp [hlen], ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hprod, hα, List.map_cons, List.prod_cons]
      have hαq : (MvPolynomial.C α * (MvPolynomial.C α⁻¹ * MvPolynomial.C q.2) : MvPolynomial (Fin 7) F) =
          MvPolynomial.C q.2 := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα0, map_one, one_mul]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
      calc (MvPolynomial.C α * g + MvPolynomial.C q.2) *
              (MvPolynomial.C c_g * (as_.map fun a => g + MvPolynomial.C a).prod)
          = (MvPolynomial.C α * g + MvPolynomial.C α * (MvPolynomial.C α⁻¹ * MvPolynomial.C q.2)) *
              (MvPolynomial.C c_g * (as_.map fun a => g + MvPolynomial.C a).prod) := by rw [hαq]
        _ = MvPolynomial.C α * MvPolynomial.C c_g *
              ((g + MvPolynomial.C α⁻¹ * MvPolynomial.C q.2) *
                (as_.map fun a => g + MvPolynomial.C a).prod) := by ring
    · rw [List.map_cons, List.prod_cons, htop, hα, List.length_cons, pow_succ']
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring

private lemma list_len1 {α : Type*} : ∀ (L : List α), L.length = 1 → ∃ a, L = [a]
  | [], h => by simp at h
  | [a], _ => ⟨a, rfl⟩
  | _ :: _ :: _, h => by simp at h

private lemma list_len2 {α : Type*} : ∀ (L : List α), L.length = 2 → ∃ a b, L = [a, b]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => ⟨a, b, rfl⟩
  | _ :: _ :: _ :: _, h => by simp at h

private lemma orbit3a_five_hone_os {F : Type*} [Field F] {r : Fin 5 → F}
    {M_other : List (MvPolynomial (Fin 7) F)} {c_o : Fin 5 → F}
    {os : Fin 5 → List (MvPolynomial (Fin 7) F × F)}
    (hspec_os : ∀ k, r k ≠ 0 → (os k).length = M_other.length ∧
      MvPolynomial.C (c_o k) * ((os k).map Prod.fst).prod = M_other.prod)
    (hm1 : M_other.length = 1) {l₀ : MvPolynomial (Fin 7) F} (hMo_eq : M_other = [l₀])
    {k : Fin 5} (hrk : r k ≠ 0) :
    ∃ a : F, MvPolynomial.C (c_o k) * ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod =
      l₀ + MvPolynomial.C a := by
  obtain ⟨hos_len, hco_eq⟩ := hspec_os k hrk
  obtain ⟨q, hq_eq_list⟩ := list_len1 (os k) (by rw [hos_len, hm1])
  have hq_eq : MvPolynomial.C (c_o k) * q.1 = l₀ := by simpa [hq_eq_list, hMo_eq] using hco_eq
  refine ⟨c_o k * q.2, ?_⟩
  rw [hq_eq_list, ← hq_eq]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_add, map_mul]

private lemma orbit3a_five_xy_dvd_d3 {F : Type*} [Field F]
    {r : Fin 5 → F} {i_top : Fin 5} (hr_top : r i_top = 1)
    {P : Fin 5 → MvPolynomial (Fin 7) F}
    (_hP_diff : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (P k₁ - P k₂).totalDegree ≤ 2)
    (hcoord_span : ∀ j : Fin 4, ∃ γ : F, orbit3aCoordFun F j - γ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) })
    {c_base : F} {vx vy : ℕ} (hvx : 1 ≤ vx) (hvy : 1 ≤ vy)
    {M_other : List (MvPolynomial (Fin 7) F)} (hD_sum : vx + vy + M_other.length = 3)
    (hMo : ∀ ℓ ∈ M_other, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧
      ¬ Associated ℓ (MvPolynomial.X 0) ∧ ¬ Associated ℓ (MvPolynomial.X 1))
    {c_o : Fin 5 → F} {ps : Fin 5 → List (MvPolynomial (Fin 7) F × F)}
    {ex : Fin 5 → List F} {os : Fin 5 → List (MvPolynomial (Fin 7) F × F)}
    (hspec : ∀ k : Fin 5, r k ≠ 0 →
      c_o k ≠ 0 ∧ (ps k).length = min vx vy ∧ (ex k).length = vx + vy - 2 * min vx vy ∧
      (os k).length = M_other.length ∧ (∀ pr ∈ ps k, pr.1.IsHomogeneous 1) ∧
      (∀ q ∈ os k, q.1 ∈ M_other ∧ q.1.IsHomogeneous 1 ∧ q.1 ≠ 0 ∧
        ¬ Associated q.1 (MvPolynomial.X 0) ∧ ¬ Associated q.1 (MvPolynomial.X 1)) ∧
      P k = MvPolynomial.C (c_base * c_o k) *
        ((ps k).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
        ((ex k).map fun γ => (if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0) + MvPolynomial.C γ).prod *
        ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod ∧
      MvPolynomial.C (c_o k) * ((os k).map Prod.fst).prod = M_other.prod ∧
      ((∀ k' : Fin 5, r k' ≠ 0) → (k = 0 ∨ k = 1) → ∀ pr ∈ ps k, evalXY0 F pr.1 = 0)) : False := by
  classical
  let s : ℕ := min vx vy
  let e : ℕ := vx + vy - 2 * s
  let m_other : ℕ := M_other.length
  let u_ex : MvPolynomial (Fin 7) F := if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0
  have hu_ex1 : u_ex.IsHomogeneous 1 := by
    dsimp only [u_ex]; split_ifs <;> exact MvPolynomial.isHomogeneous_X F _
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  obtain ⟨α₂, hα₂⟩ := hcoord_span 2
  have hT2 : ∃ α₂ : F, orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) } :=
    ⟨α₂, hα₂⟩
  have hs_eq1 : s = 1 := by dsimp only [s]; omega
  by_cases hm0 : m_other = 0
  · have he1 : e = 1 := by dsimp only [e, s, m_other] at *; omega
    have hMo_nil : M_other = [] := List.length_eq_zero_iff.mp hm0
    have hk_form : ∀ k : Fin 5, ∃ (L : MvPolynomial (Fin 7) F) (d a : F),
        r k ≠ 0 → L.IsHomogeneous 1 ∧ P k = MvPolynomial.C c_base *
          (MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d) * (u_ex + MvPolynomial.C a) := by
      intro k
      by_cases hrk : r k ≠ 0
      · obtain ⟨_, hpsl, hexl, hosl, hpsh, _, hPk, hco_eq, _⟩ := hspec k hrk
        have hos_nil : os k = [] := List.length_eq_zero_iff.mp (hosl.trans hm0)
        have hco1 : c_o k = 1 := by
          rw [hos_nil, hMo_nil] at hco_eq; simp at hco_eq
          exact by simpa using congrArg (MvPolynomial.eval 0) hco_eq
        obtain ⟨pr, hps_c⟩ := list_len1 (ps k) (hpsl.trans hs_eq1)
        obtain ⟨a, hex_c⟩ := list_len1 (ex k) (hexl.trans he1)
        refine ⟨pr.1, pr.2, a, fun _ => ⟨hpsh pr (by simp [hps_c]), ?_⟩⟩
        rw [hPk, hps_c, hex_c, hos_nil, hco1, mul_one]; simp [mul_assoc, u_ex]
      · exact ⟨0, 0, 0, fun h => absurd h hrk⟩
    choose L_fn d_fn a_fn hk_full using hk_form
    exact orbit3a_d3_close hu_ex1 (fun k hrk => (hk_full k hrk).1) (fun k hrk => (hk_full k hrk).2) hT2 hr_top
  · have hm1 : m_other = 1 := by dsimp only [m_other] at *; omega
    have he0 : e = 0 := by dsimp only [e, s, m_other] at *; omega
    obtain ⟨l₀, hMo_c⟩ := list_len1 M_other hm1
    have hl₀1 : l₀.IsHomogeneous 1 := (hMo l₀ (by simp [hMo_c])).1
    have hk_form : ∀ k : Fin 5, ∃ (L : MvPolynomial (Fin 7) F) (d a : F),
        r k ≠ 0 → L.IsHomogeneous 1 ∧ P k = MvPolynomial.C c_base *
          (MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d) * (l₀ + MvPolynomial.C a) := by
      intro k
      by_cases hrk : r k ≠ 0
      · obtain ⟨_, hpsl, hexl, _, hpsh, _, hPk, _, _⟩ := hspec k hrk
        obtain ⟨a, ha⟩ := orbit3a_five_hone_os (fun k' hrk' => ⟨(hspec k' hrk').2.2.2.1, (hspec k' hrk').2.2.2.2.2.2.2.1⟩)
          hm1 hMo_c hrk
        obtain ⟨pr, hps_c⟩ := list_len1 (ps k) (hpsl.trans hs_eq1)
        have hex_nil : ex k = [] := List.length_eq_zero_iff.mp (hexl.trans he0)
        refine ⟨pr.1, pr.2, a, fun _ => ⟨hpsh pr (by simp [hps_c]), ?_⟩⟩
        rw [hPk, hps_c, hex_nil, map_mul, mul_assoc, mul_assoc, ← ha]
        simp [mul_assoc, mul_left_comm, mul_comm]
      · exact ⟨0, 0, 0, fun h => absurd h hrk⟩
    choose L_fn d_fn a_fn hk_full using hk_form
    exact orbit3a_d3_close hl₀1 (fun k hrk => (hk_full k hrk).1) (fun k hrk => (hk_full k hrk).2) hT2 hr_top

private lemma orbit3a_five_xy_dvd_d4 {F : Type*} [Field F]
    {r : Fin 5 → F} {i_top : Fin 5} (hr_top : r i_top = 1)
    {P : Fin 5 → MvPolynomial (Fin 7) F}
    (hP_diff : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (P k₁ - P k₂).totalDegree ≤ 2)
    (hcoord_span : ∀ j : Fin 4, ∃ γ : F, orbit3aCoordFun F j - γ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) })
    {c_base : F} (hc_base : c_base ≠ 0) {vx vy : ℕ} (hvx : 1 ≤ vx) (hvy : 1 ≤ vy)
    {M_other : List (MvPolynomial (Fin 7) F)} (hD_sum : vx + vy + M_other.length = 4)
    (hMo : ∀ ℓ ∈ M_other, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧
      ¬ Associated ℓ (MvPolynomial.X 0) ∧ ¬ Associated ℓ (MvPolynomial.X 1))
    {c_o : Fin 5 → F} {ps : Fin 5 → List (MvPolynomial (Fin 7) F × F)}
    {ex : Fin 5 → List F} {os : Fin 5 → List (MvPolynomial (Fin 7) F × F)}
    (hspec : ∀ k : Fin 5, r k ≠ 0 →
      c_o k ≠ 0 ∧ (ps k).length = min vx vy ∧ (ex k).length = vx + vy - 2 * min vx vy ∧
      (os k).length = M_other.length ∧ (∀ pr ∈ ps k, pr.1.IsHomogeneous 1) ∧
      (∀ q ∈ os k, q.1 ∈ M_other ∧ q.1.IsHomogeneous 1 ∧ q.1 ≠ 0 ∧
        ¬ Associated q.1 (MvPolynomial.X 0) ∧ ¬ Associated q.1 (MvPolynomial.X 1)) ∧
      P k = MvPolynomial.C (c_base * c_o k) *
        ((ps k).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
        ((ex k).map fun γ => (if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0) + MvPolynomial.C γ).prod *
        ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod ∧
      MvPolynomial.C (c_o k) * ((os k).map Prod.fst).prod = M_other.prod ∧
      ((∀ k' : Fin 5, r k' ≠ 0) → (k = 0 ∨ k = 1) → ∀ pr ∈ ps k, evalXY0 F pr.1 = 0)) : False := by
  classical
  let s : ℕ := min vx vy
  let e : ℕ := vx + vy - 2 * s
  let m_other : ℕ := M_other.length
  let u_ex : MvPolynomial (Fin 7) F := if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0
  have hu_ex1 : u_ex.IsHomogeneous 1 := by
    dsimp only [u_ex]; split_ifs <;> exact MvPolynomial.isHomogeneous_X F _
  have hu_ex0 : u_ex ≠ 0 := by
    dsimp only [u_ex]; split_ifs <;> exact MvPolynomial.X_ne_zero _
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  obtain ⟨α₂, hα₂⟩ := hcoord_span 2
  have hT2 : ∃ α₂ : F, orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) } :=
    ⟨α₂, hα₂⟩
  by_cases hs2 : s = 2
  · have hm0 : m_other = 0 := by dsimp only [s, m_other] at *; omega
    have he0 : e = 0 := by dsimp only [e, s, m_other] at *; omega
    have hMo_nil : M_other = [] := List.length_eq_zero_iff.mp hm0
    have hk_form : ∀ k : Fin 5, ∃ (L1 L2 : MvPolynomial (Fin 7) F) (d1 d2 : F),
        r k ≠ 0 → L1.IsHomogeneous 1 ∧ L2.IsHomogeneous 1 ∧
        P k = MvPolynomial.C c_base *
          (MvPolynomial.X 0 * MvPolynomial.X 1 + L1 + MvPolynomial.C d1) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 + L2 + MvPolynomial.C d2) ∧
        ((∀ k', r k' ≠ 0) → (k = 0 ∨ k = 1) → evalXY0 F L1 = 0 ∧ evalXY0 F L2 = 0) := by
      intro k
      by_cases hrk : r k ≠ 0
      · obtain ⟨_, hpsl, hexl, hosl, hpsh, _, hPk, hco_eq, hxy⟩ := hspec k hrk
        have hos_nil : os k = [] := List.length_eq_zero_iff.mp (hosl.trans hm0)
        have hco1 : c_o k = 1 := by
          rw [hos_nil, hMo_nil] at hco_eq; simp at hco_eq
          exact by simpa using congrArg (MvPolynomial.eval 0) hco_eq
        have hex_nil : ex k = [] := List.length_eq_zero_iff.mp (hexl.trans he0)
        obtain ⟨p1, p2, hps_c⟩ := list_len2 (ps k) (hpsl.trans hs2)
        refine ⟨p1.1, p2.1, p1.2, p2.2, fun _ =>
          ⟨hpsh p1 (by simp [hps_c]), hpsh p2 (by simp [hps_c]), ?_, ?_⟩⟩
        · rw [hPk, hps_c, hex_nil, hos_nil, hco1, mul_one]; simp [mul_assoc]
        · intro hall hk01; exact ⟨hxy hall hk01 p1 (by simp [hps_c]), hxy hall hk01 p2 (by simp [hps_c])⟩
      · exact ⟨0, 0, 0, 0, fun h => absurd h hrk⟩
    choose L1 L2 d1 d2 hk_full using hk_form
    exact orbit3a_d4_22_close hr_top hc_base (fun k hrk => (hk_full k hrk).1) (fun k hrk => (hk_full k hrk).2.1)
      (fun k hrk => (hk_full k hrk).2.2.1) hP_diff hcoord_span
      (fun hall k hk01 => (hk_full k (hall k)).2.2.2 hall hk01)
  · have hs1' : s = 1 := by dsimp only [s] at *; omega
    rcases Nat.lt_trichotomy m_other 1 with hm0 | hm1 | hm_ge2
    · have hm0' : m_other = 0 := by omega
      have he2 : e = 2 := by dsimp only [e, s, m_other] at *; omega
      have hMo_nil : M_other = [] := List.length_eq_zero_iff.mp hm0'
      have hk_form : ∀ k : Fin 5, ∃ (L : MvPolynomial (Fin 7) F) (d α β : F),
          r k ≠ 0 → L.IsHomogeneous 1 ∧ P k = MvPolynomial.C c_base *
            (MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d) *
            (u_ex + MvPolynomial.C α) * (u_ex + MvPolynomial.C β) := by
        intro k
        by_cases hrk : r k ≠ 0
        · obtain ⟨_, hpsl, hexl, hosl, hpsh, _, hPk, hco_eq, _⟩ := hspec k hrk
          have hos_nil : os k = [] := List.length_eq_zero_iff.mp (hosl.trans hm0')
          have hco1 : c_o k = 1 := by
            rw [hos_nil, hMo_nil] at hco_eq; simp at hco_eq
            exact by simpa using congrArg (MvPolynomial.eval 0) hco_eq
          obtain ⟨p1, hps_c⟩ := list_len1 (ps k) (hpsl.trans hs1')
          obtain ⟨α, β, hex_c⟩ := list_len2 (ex k) (hexl.trans he2)
          refine ⟨p1.1, p1.2, α, β, fun _ => ⟨hpsh p1 (by simp [hps_c]), ?_⟩⟩
          rw [hPk, hps_c, hex_c, hos_nil, hco1, mul_one]; simp [mul_assoc, u_ex]
        · exact ⟨0, 0, 0, 0, fun h => absurd h hrk⟩
      choose L_fn d_fn α_fn β_fn hk_full using hk_form
      exact orbit3a_d4_31_close hu_ex1 (fun k hrk => (hk_full k hrk).1) (fun k hrk => (hk_full k hrk).2) hT2 hr_top
    · have he1 : e = 1 := by dsimp only [e, s, m_other] at *; omega
      obtain ⟨l₀, hMo_c⟩ := list_len1 M_other hm1
      obtain ⟨hl₀1, hl₀0, hn0, hn1⟩ := hMo l₀ (by simp [hMo_c])
      let v_ex : MvPolynomial (Fin 7) F := if vx ≤ vy then MvPolynomial.X 0 else MvPolynomial.X 1
      have hv_ex1 : v_ex.IsHomogeneous 1 := by dsimp only [v_ex]; split_ifs <;> exact MvPolynomial.isHomogeneous_X F _
      have huv : u_ex * v_ex = MvPolynomial.X 0 * MvPolynomial.X 1 := by
        dsimp only [u_ex, v_ex]; split_ifs <;> [exact mul_comm _ _; rfl]
      have hnu : ¬ Associated l₀ u_ex := by
        dsimp only [u_ex]; split_ifs <;> [exact hn1; exact hn0]
      have hk_form : ∀ k : Fin 5, ∃ (L : MvPolynomial (Fin 7) F) (d α a : F),
          r k ≠ 0 → L.IsHomogeneous 1 ∧ P k = MvPolynomial.C c_base *
            ((MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d) *
              (u_ex + MvPolynomial.C α) * (l₀ + MvPolynomial.C a)) := by
        intro k
        by_cases hrk : r k ≠ 0
        · obtain ⟨_, hpsl, hexl, _, hpsh, _, hPk, _, _⟩ := hspec k hrk
          obtain ⟨a, ha⟩ := orbit3a_five_hone_os (fun k' hrk' => ⟨(hspec k' hrk').2.2.2.1, (hspec k' hrk').2.2.2.2.2.2.2.1⟩)
            hm1 hMo_c hrk
          obtain ⟨p1, hps_c⟩ := list_len1 (ps k) (hpsl.trans hs1')
          obtain ⟨α, hex_c⟩ := list_len1 (ex k) (hexl.trans he1)
          refine ⟨p1.1, p1.2, α, a, fun _ => ⟨hpsh p1 (by simp [hps_c]), ?_⟩⟩
          rw [hPk, hps_c, hex_c, map_mul, ← ha]
          dsimp only [u_ex]
          simp [mul_assoc, mul_left_comm, mul_comm]
        · exact ⟨0, 0, 0, 0, fun h => absurd h hrk⟩
      choose L_fn d_fn α_fn a_fn hk_full using hk_form
      refine orbit3a_T2_not_xy_plus_mul_line l₀ hl₀1 (fun q hq => ?_) α₂ hα₂
      obtain ⟨k, hrk, rfl⟩ := hq
      have hdiff_in : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn k + MvPolynomial.C (d_fn k)) *
            (u_ex + MvPolynomial.C (α_fn k)) * (l₀ + MvPolynomial.C (a_fn k)) -
          (MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn i_top + MvPolynomial.C (d_fn i_top)) *
            (u_ex + MvPolynomial.C (α_fn i_top)) * (l₀ + MvPolynomial.C (a_fn i_top))).totalDegree ≤ 2 := by
        set inner : MvPolynomial (Fin 7) F := _ - _
        by_cases hi0 : inner = 0
        · simp [hi0]
        · have hm := totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_base) hi0
          have hsub : P k - P i_top = MvPolynomial.C c_base * inner := by
            rw [(hk_full k hrk).2, (hk_full i_top hr_itop_ne).2]; ring
          rw [← hsub, MvPolynomial.totalDegree_C, zero_add] at hm
          rw [← hm]; exact hP_diff k i_top hrk hr_itop_ne
      obtain ⟨M, hM, hMeq⟩ := d4_m_other_1_diff (hk_full k hrk).1 (hk_full i_top hr_itop_ne).1
        hu_ex1 hu_ex0 huv hv_ex1 hl₀1 hl₀0 hn0 hn1 hnu hdiff_in
      have hsc : ∀ x : MvPolynomial (Fin 7) F, MvPolynomial.C c_base * x = c_base • x := fun x => by
        simp [Algebra.smul_def]
      refine ⟨0, c_base • M, isHomogeneous_smul _ hM, ?_⟩
      rw [zero_smul, zero_add, (hk_full k hrk).2, (hk_full i_top hr_itop_ne).2, ← mul_sub,
        hsc, map_smul, hMeq, smul_mul_assoc]
    · have hm2 : m_other = 2 := by dsimp only [s, m_other] at *; omega
      have he0 : e = 0 := by dsimp only [e, s, m_other] at *; omega
      obtain ⟨l₁, l₂, hMo_c⟩ := list_len2 M_other hm2
      obtain ⟨hl₁1, hl₁0, hn₁0, hn₁1⟩ := hMo l₁ (by simp [hMo_c])
      obtain ⟨hl₂1, hl₂0, hn₂0, hn₂1⟩ := hMo l₂ (by simp [hMo_c])
      have hk_form : ∀ k : Fin 5, ∃ (L : MvPolynomial (Fin 7) F) (d a b : F),
          r k ≠ 0 → L.IsHomogeneous 1 ∧ P k = MvPolynomial.C c_base *
            ((MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d) *
              (l₁ + MvPolynomial.C a) * (l₂ + MvPolynomial.C b)) := by
        intro k
        by_cases hrk : r k ≠ 0
        · obtain ⟨hc_o, hpsl, hexl, hosl, hpsh, hos_mem, hPk, hco_eq, _⟩ := hspec k hrk
          obtain ⟨p1, hps_c⟩ := list_len1 (ps k) (hpsl.trans hs1')
          have hex_nil : ex k = [] := List.length_eq_zero_iff.mp (hexl.trans he0)
          obtain ⟨q₁, q₂, hos_c⟩ := list_len2 (os k) (hosl.trans hm2)
          have hq₁ := hos_mem q₁ (by simp [hos_c])
          have hq₂ := hos_mem q₂ (by simp [hos_c])
          have hco2 : MvPolynomial.C (c_o k) * (q₁.1 * q₂.1) = l₁ * l₂ := by
            simpa [hos_c, hMo_c] using hco_eq
          obtain ⟨a', b', hab⟩ := two_elem_assoc_match hc_o ⟨hq₁.2.1, hq₁.2.2.1⟩ ⟨hq₂.2.1, hq₂.2.2.1⟩
            ⟨hl₁1, hl₁0⟩ ⟨hl₂1, hl₂0⟩ hco2 q₁.2 q₂.2
          refine ⟨p1.1, p1.2, a', b', fun _ => ⟨hpsh p1 (by simp [hps_c]), ?_⟩⟩
          rw [mul_assoc (MvPolynomial.X 0 * MvPolynomial.X 1 + p1.1 + MvPolynomial.C p1.2), ← hab,
            hPk, hps_c, hex_nil, hos_c, map_mul]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          ring
        · exact ⟨0, 0, 0, 0, fun h => absurd h hrk⟩
      choose L_fn d_fn a_fn b_fn hk_full using hk_form
      refine orbit3a_T2_not_xy_plus_pair l₁ l₂ hl₁1 hl₂1 (fun q hq => ?_) α₂ hα₂
      obtain ⟨k, hrk, rfl⟩ := hq
      have hdiff_in : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn k + MvPolynomial.C (d_fn k)) *
            (l₁ + MvPolynomial.C (a_fn k)) * (l₂ + MvPolynomial.C (b_fn k)) -
          (MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn i_top + MvPolynomial.C (d_fn i_top)) *
            (l₁ + MvPolynomial.C (a_fn i_top)) * (l₂ + MvPolynomial.C (b_fn i_top))).totalDegree ≤ 2 := by
        set inner : MvPolynomial (Fin 7) F := _ - _
        by_cases hi0 : inner = 0
        · simp [hi0]
        · have hm := totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_base) hi0
          have hsub : P k - P i_top = MvPolynomial.C c_base * inner := by
            rw [(hk_full k hrk).2, (hk_full i_top hr_itop_ne).2]; ring
          rw [← hsub, MvPolynomial.totalDegree_C, zero_add] at hm
          rw [← hm]; exact hP_diff k i_top hrk hr_itop_ne
      have hmem := d4_m_other_2_diff (hk_full k hrk).1 (hk_full i_top hr_itop_ne).1
        hl₁1 hl₁0 hn₁0 hn₁1 hl₂1 hl₂0 hn₂0 hn₂1 hdiff_in
      have hsc : ∀ x : MvPolynomial (Fin 7) F, MvPolynomial.C c_base * x = c_base • x := fun x => by
        simp [Algebra.smul_def]
      rw [(hk_full k hrk).2, (hk_full i_top hr_itop_ne).2, ← mul_sub, hsc, map_smul]
      exact Submodule.smul_mem _ _ hmem

private lemma orbit3a_five_xy_dvd_close {F : Type*} [Field F] {D : ℕ} (hD3 : 3 ≤ D)
    {r : Fin 5 → F} {i_top : Fin 5} (hr_top : r i_top = 1)
    {P : Fin 5 → MvPolynomial (Fin 7) F}
    (hP_diff : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (P k₁ - P k₂).totalDegree ≤ 2)
    (hcoord_span : ∀ j : Fin 4, ∃ γ : F, orbit3aCoordFun F j - γ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) })
    {c_base : F} (hc_base : c_base ≠ 0) {vx vy : ℕ} (hvx : 1 ≤ vx) (hvy : 1 ≤ vy)
    {M_other : List (MvPolynomial (Fin 7) F)} (hD_sum : vx + vy + M_other.length = D)
    (hMo : ∀ ℓ ∈ M_other, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧
      ¬ Associated ℓ (MvPolynomial.X 0) ∧ ¬ Associated ℓ (MvPolynomial.X 1))
    (hdecomp : ∀ k, r k ≠ 0 → ∃ (c_o : F) (ps : List (MvPolynomial (Fin 7) F × F))
      (ex : List F) (os : List (MvPolynomial (Fin 7) F × F)),
      c_o ≠ 0 ∧ ps.length = min vx vy ∧ ex.length = vx + vy - 2 * min vx vy ∧
      os.length = M_other.length ∧ (∀ pr ∈ ps, pr.1.IsHomogeneous 1) ∧
      (∀ q ∈ os, q.1 ∈ M_other ∧ q.1.IsHomogeneous 1 ∧ q.1 ≠ 0 ∧
        ¬ Associated q.1 (MvPolynomial.X 0) ∧ ¬ Associated q.1 (MvPolynomial.X 1)) ∧
      P k = MvPolynomial.C (c_base * c_o) *
        (ps.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
        (ex.map fun γ => (if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0) + MvPolynomial.C γ).prod *
        (os.map fun q => q.1 + MvPolynomial.C q.2).prod ∧
      MvPolynomial.C c_o * (os.map Prod.fst).prod = M_other.prod ∧
      ((∀ k' : Fin 5, r k' ≠ 0) → (k = 0 ∨ k = 1) → ∀ pr ∈ ps, evalXY0 F pr.1 = 0)) : False := by
  classical
  let s : ℕ := min vx vy
  let e : ℕ := vx + vy - 2 * s
  let m_other : ℕ := M_other.length
  let u_ex : MvPolynomial (Fin 7) F := if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0
  have hs1 : 1 ≤ s := le_min hvx hvy
  have h2s_e : 2 * s + e = vx + vy := by dsimp only [s, e]; omega
  have hu_ex1 : u_ex.IsHomogeneous 1 := by
    dsimp only [u_ex]; split_ifs <;> exact MvPolynomial.isHomogeneous_X F _
  have hu_ex0 : u_ex ≠ 0 := by
    dsimp only [u_ex]; split_ifs <;> exact MvPolynomial.X_ne_zero _
  have hu_ex_or : u_ex = MvPolynomial.X 0 ∨ u_ex = MvPolynomial.X 1 := by
    dsimp only [u_ex]; split_ifs with h <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hex_full : ∀ k : Fin 5, ∃ (c_o : F) (ps : List (MvPolynomial (Fin 7) F × F))
      (ex : List F) (os : List (MvPolynomial (Fin 7) F × F)),
      r k ≠ 0 →
      c_o ≠ 0 ∧ ps.length = s ∧ ex.length = e ∧ os.length = m_other ∧
      (∀ pr ∈ ps, pr.1.IsHomogeneous 1) ∧
      (∀ q ∈ os, q.1 ∈ M_other ∧ q.1.IsHomogeneous 1 ∧ q.1 ≠ 0 ∧
        ¬ Associated q.1 (MvPolynomial.X 0) ∧ ¬ Associated q.1 (MvPolynomial.X 1)) ∧
      P k = MvPolynomial.C (c_base * c_o) *
        (ps.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
        (ex.map fun γ => u_ex + MvPolynomial.C γ).prod *
        (os.map fun q => q.1 + MvPolynomial.C q.2).prod ∧
      MvPolynomial.C c_o * (os.map Prod.fst).prod = M_other.prod ∧
      ((∀ k' : Fin 5, r k' ≠ 0) → (k = 0 ∨ k = 1) → ∀ pr ∈ ps, evalXY0 F pr.1 = 0) := by
    intro k
    by_cases hrk : r k ≠ 0
    · obtain ⟨c_o, ps, ex, os, h1, h2', h3, h4, h5, h6, h7, h8, h9⟩ := hdecomp k hrk
      exact ⟨c_o, ps, ex, os, fun _ => ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9⟩⟩
    · exact ⟨1, [], [], [], fun hk => absurd hk hrk⟩
  choose c_o ps ex os hspec using hex_full
  have hr_itop_ne : r i_top ≠ 0 := by simp [hr_top]
  obtain ⟨α₂, hα₂⟩ := hcoord_span 2
  have hT2 : ∃ α₂ : F, orbit3aCoordFun F 2 - α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) } :=
    ⟨α₂, hα₂⟩
  have hone_os : m_other = 1 → ∀ l₀ : MvPolynomial (Fin 7) F, M_other = [l₀] →
      ∀ k, r k ≠ 0 → ∃ a : F,
        MvPolynomial.C (c_o k) * ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod =
          l₀ + MvPolynomial.C a := fun hm1 l₀ hMo_eq k hrk =>
    orbit3a_five_hone_os (fun k' hrk' => ⟨(hspec k' hrk').2.2.2.1, (hspec k' hrk').2.2.2.2.2.2.2.1⟩)
      hm1 hMo_eq hrk
  rcases Nat.lt_trichotomy D 4 with hDlt4 | rfl | hD5
  · have hD3' : D = 3 := by omega
    subst hD3'
    exact orbit3a_five_xy_dvd_d3 hr_top hP_diff hcoord_span hvx hvy hD_sum hMo hspec
  · exact orbit3a_five_xy_dvd_d4 hr_top hP_diff hcoord_span hc_base hvx hvy hD_sum hMo hspec
  · let R_fn : Fin 5 → MvPolynomial (Fin 7) F := fun k => MvPolynomial.C c_base *
      ((ps k).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
      ((ex k).map fun γ => u_ex + MvPolynomial.C γ).prod
    have hR_prop : ∀ k, r k ≠ 0 → (R_fn k).totalDegree ≤ D - m_other ∧
        MvPolynomial.homogeneousComponent (D - m_other) (R_fn k) =
          MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy := by
      intro k hrk
      obtain ⟨_, hpsl, hexl, _, hpsh, _, _, _, _⟩ := hspec k hrk
      have hqt := quad_list_top (ps k) hpsh
      have hex_deg1 : ∀ u ∈ (ex k).map fun γ => u_ex + MvPolynomial.C γ, u.totalDegree = 1 := by
        intro u hu; obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hu
        rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
          (by rw [MvPolynomial.totalDegree_C, hu_ex1.totalDegree hu_ex0]; omega), hu_ex1.totalDegree hu_ex0]
      have hxt := affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero hex_deg1
      simp only [map_one, one_mul, List.length_map] at hxt
      have hqne : ((ps k).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod ≠ 0 :=
        fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hqt; omega
      have hxne : ((ex k).map fun γ => u_ex + MvPolynomial.C γ).prod ≠ 0 :=
        List.prod_ne_zero fun h0 => absurd (hex_deg1 0 h0) (by simp)
      have hR_deg : (R_fn k).totalDegree = D - m_other := by
        dsimp only [R_fn]
        rw [totalDegree_mul_eq (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc_base) hqne) hxne,
          totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_base) hqne, MvPolynomial.totalDegree_C,
          zero_add, hqt.1, hxt.1, hpsl, hexl]
        change 2 * s + e = D - M_other.length; omega
      refine ⟨hR_deg.le, ?_⟩
      have hDm : D - m_other = 2 * (ps k).length + (ex k).length := by
        rw [hpsl, hexl]; dsimp only [m_other]; omega
      rw [hDm]
      have hmul := homogeneousComponent_top_mul (MvPolynomial.C c_base *
        ((ps k).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod)
        ((ex k).map fun γ => u_ex + MvPolynomial.C γ).prod
      rw [totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_base) hqne, MvPolynomial.totalDegree_C,
        zero_add, hqt.1, hxt.1] at hmul
      have hmul0 := homogeneousComponent_top_mul (MvPolynomial.C c_base)
        ((ps k).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod
      rw [MvPolynomial.totalDegree_C, zero_add, hqt.1,
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C (Fin 7) c_base), hqt.2] at hmul0
      have hex_hom1 : ∀ γ : F, MvPolynomial.homogeneousComponent 1 (u_ex + MvPolynomial.C γ) = u_ex := fun γ => by
        rw [map_add, MvPolynomial.homogeneousComponent_eq_self hu_ex1,
          (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 7) γ)).trans
            (ite_eq_right (by decide)), add_zero]
      have hmap : ((ex k).map fun γ => u_ex + MvPolynomial.C γ).map (MvPolynomial.homogeneousComponent 1) =
          List.replicate (ex k).length u_ex := by
        induction ex k with
        | nil => rfl
        | cons γ gs ih => rw [List.map_cons, List.map_cons, hex_hom1, ih, List.length_cons, List.replicate_succ]
      rw [hmul, hmul0, hxt.2, hmap, List.prod_replicate, hpsl, hexl]
      dsimp only [u_ex]
      by_cases hxy_le : vx ≤ vy
      · have hu_if : (if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0 : MvPolynomial (Fin 7) F) =
            MvPolynomial.X 1 := by simp [hxy_le]
        rw [hu_if, show s = vx from min_eq_left hxy_le, show e = vy - vx by dsimp only [e]; omega]
        calc (MvPolynomial.C c_base * (MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vx) *
                MvPolynomial.X 1 ^ (vy - vx) : MvPolynomial (Fin 7) F)
            = MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx *
                (MvPolynomial.X 1 ^ vx * MvPolynomial.X 1 ^ (vy - vx)) := by ring
          _ = MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy := by
              rw [← pow_add, Nat.add_sub_cancel' hxy_le]
      · have hu_if : (if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0 : MvPolynomial (Fin 7) F) =
            MvPolynomial.X 0 := by simp [hxy_le]
        rw [hu_if, show s = vy from min_eq_right (by omega), show e = vx - vy by dsimp only [e]; omega]
        calc (MvPolynomial.C c_base * (MvPolynomial.X 0 ^ vy * MvPolynomial.X 1 ^ vy) *
                MvPolynomial.X 0 ^ (vx - vy) : MvPolynomial (Fin 7) F)
            = MvPolynomial.C c_base * (MvPolynomial.X 0 ^ vy * MvPolynomial.X 0 ^ (vx - vy)) *
                MvPolynomial.X 1 ^ vy := by ring
          _ = MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hRtop_ne : (MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy :
        MvPolynomial (Fin 7) F) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc_base) (pow_ne_zero vx (MvPolynomial.X_ne_zero 0)))
        (pow_ne_zero vy (MvPolynomial.X_ne_zero 1))
    have hndvd_R : ∀ l : MvPolynomial (Fin 7) F, l.IsHomogeneous 1 → l ≠ 0 →
        ¬ Associated l (MvPolynomial.X 0) → ¬ Associated l (MvPolynomial.X 1) →
        ¬ l ∣ (MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy) := by
      intro l hl1 hl0 hn0 hn1 hdvd
      have hlp : Prime l := mvPolynomial_prime_of_totalDegree_one (hl1.totalDegree hl0)
      have hxp : ∀ (i : Fin 7) (hn : ¬ Associated l (MvPolynomial.X i)) (n : ℕ), ¬ l ∣ MvPolynomial.X i ^ n := by
        intro i hn n hd
        have hx1 := hlp.dvd_of_dvd_pow hd
        have hxi_p : Prime (MvPolynomial.X i : MvPolynomial (Fin 7) F) :=
          mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.isHomogeneous_X F i).totalDegree (MvPolynomial.X_ne_zero i))
        obtain ⟨q, hq⟩ := hx1
        rcases hxi_p.irreducible.isUnit_or_isUnit hq with hlu | hqu
        · exact hlp.not_isUnit hlu
        · obtain ⟨uc, huc⟩ := hqu; exact hn ⟨uc, by rw [hq, huc]⟩
      rcases hlp.dvd_or_dvd hdvd with h0 | h1
      · rcases hlp.dvd_or_dvd h0 with hC | hx0
        · exact hc_base (prime_dvd_C_eq_zero hl1 hl0 hC)
        · exact hxp 0 hn0 vx hx0
      · exact hxp 1 hn1 vy h1
    rcases Nat.lt_trichotomy m_other 2 with hm_lt2 | hm2 | hm_ge3
    · by_cases hm0 : m_other = 0
      · have hMo_nil : M_other = [] := List.length_eq_zero_iff.mp hm0
        have hk_form : ∀ k, r k ≠ 0 → P k = MvPolynomial.C c_base *
            ((ps k).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
            ((ex k).map fun α => u_ex + MvPolynomial.C α).prod := by
          intro k hrk
          obtain ⟨_, _, _, hosl, _, _, hPk, hco_eq, _⟩ := hspec k hrk
          have hos_nil : os k = [] := List.length_eq_zero_iff.mp (hosl.trans hm0)
          have hco1 : c_o k = 1 := by
            rw [hos_nil, hMo_nil] at hco_eq; simp at hco_eq
            exact by simpa using congrArg (MvPolynomial.eval 0) hco_eq
          rw [hPk, hos_nil, hco1, mul_one]; simp [mul_assoc]
        exact d5_m_other_0_weighted hD5 hs1 (by omega) hr_top hc_base hu_ex_or
          (fun k hrk => (hspec k hrk).2.1) (fun k hrk => by rw [(hspec k hrk).2.2.1]; omega)
          (fun k hrk => (hspec k hrk).2.2.2.2.1) hk_form (fun k hrk => hP_diff k i_top hrk hr_itop_ne) hT2
      · have hm1 : m_other = 1 := by omega
        obtain ⟨l₀, hMo_c⟩ := list_len1 M_other hm1
        obtain ⟨hl₀1, hl₀0, hn0, hn1⟩ := hMo l₀ (by simp [hMo_c])
        have ha_ex : ∀ k : Fin 5, ∃ a : F, r k ≠ 0 →
            MvPolynomial.C (c_o k) * ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod =
              l₀ + MvPolynomial.C a := fun k => by
          by_cases hrk : r k ≠ 0
          · obtain ⟨a, ha⟩ := hone_os hm1 l₀ hMo_c k hrk
            exact ⟨a, fun _ => ha⟩
          · exact ⟨0, fun h => absurd h hrk⟩
        choose a_fn ha_fn using ha_ex
        have hPk_eq : ∀ k, r k ≠ 0 → P k = (l₀ + MvPolynomial.C (a_fn k)) * R_fn k := fun k hrk => by
          obtain ⟨_, _, _, _, _, _, hPk, _, _⟩ := hspec k hrk
          rw [hPk, map_mul, ← ha_fn k hrk]
          dsimp only [R_fn]; ring
        have hndvd0 : ¬ l₀ ∣ MvPolynomial.homogeneousComponent (D - 1) (R_fn i_top) := by
          rw [← hm1, (hR_prop i_top hr_itop_ne).2]
          exact hndvd_R l₀ hl₀1 hl₀0 hn0 hn1
        refine orbit3a_T2_not_xy_plus_mul_line l₀ hl₀1 (fun q hq => ?_) α₂ hα₂
        obtain ⟨k, hrk, rfl⟩ := hq
        obtain ⟨M, hM, hMeq⟩ := d5_m_other_1_diff hD5 hl₀1 hl₀0
          (hPk_eq k hrk) (hPk_eq i_top hr_itop_ne)
          (by simpa [hm1] using (hR_prop k hrk).1)
          (by simpa [hm1] using (hR_prop i_top hr_itop_ne).1)
          (by simpa [hm1] using (hR_prop k hrk).2.trans (hR_prop i_top hr_itop_ne).2.symm)
          hndvd0 (hP_diff k i_top hrk hr_itop_ne)
        exact ⟨0, M, hM, by simpa using hMeq⟩
    · obtain ⟨l₁, l₂, hMo_c⟩ := list_len2 M_other hm2
      obtain ⟨hl₁1, hl₁0, hn₁0, hn₁1⟩ := hMo l₁ (by simp [hMo_c])
      obtain ⟨hl₂1, hl₂0, hn₂0, hn₂1⟩ := hMo l₂ (by simp [hMo_c])
      have hab_ex : ∀ k : Fin 5, ∃ a b : F, r k ≠ 0 →
          MvPolynomial.C (c_o k) * ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod =
            (l₁ + MvPolynomial.C a) * (l₂ + MvPolynomial.C b) := fun k => by
        by_cases hrk : r k ≠ 0
        · obtain ⟨hc_o, _, _, hosl, _, hos_mem, _, hco_eq, _⟩ := hspec k hrk
          obtain ⟨q₁, q₂, hos_c⟩ := list_len2 (os k) (hosl.trans hm2)
          have hq₁ := hos_mem q₁ (by simp [hos_c])
          have hq₂ := hos_mem q₂ (by simp [hos_c])
          have hco2 : MvPolynomial.C (c_o k) * (q₁.1 * q₂.1) = l₁ * l₂ := by
            simpa [hos_c, hMo_c] using hco_eq
          obtain ⟨a', b', hab⟩ := two_elem_assoc_match hc_o ⟨hq₁.2.1, hq₁.2.2.1⟩ ⟨hq₂.2.1, hq₂.2.2.1⟩
            ⟨hl₁1, hl₁0⟩ ⟨hl₂1, hl₂0⟩ hco2 q₁.2 q₂.2
          refine ⟨a', b', fun _ => ?_⟩
          rw [hos_c]
          simpa [mul_assoc] using hab
        · exact ⟨0, 0, fun h => absurd h hrk⟩
      choose a_fn b_fn hab_fn using hab_ex
      have hPk_eq : ∀ k, r k ≠ 0 →
          P k = (l₁ + MvPolynomial.C (a_fn k)) * (l₂ + MvPolynomial.C (b_fn k)) * R_fn k :=
        fun k hrk => by
          obtain ⟨_, _, _, _, _, _, hPk, _, _⟩ := hspec k hrk
          rw [hPk, map_mul, ← hab_fn k hrk]
          dsimp only [R_fn]; ring
      have hR0_top_eq : MvPolynomial.homogeneousComponent (D - 2) (R_fn i_top) =
          MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy := by
        simpa [hm2] using (hR_prop i_top hr_itop_ne).2
      have hR0_ne : MvPolynomial.homogeneousComponent (D - 2) (R_fn i_top) ≠ 0 := by
        rw [hR0_top_eq]; exact hRtop_ne
      have hndvd1 : ¬ l₁ ∣ MvPolynomial.homogeneousComponent (D - 2) (R_fn i_top) := by
        rw [hR0_top_eq]; exact hndvd_R l₁ hl₁1 hl₁0 hn₁0 hn₁1
      have hndvd2 : ¬ l₂ ∣ MvPolynomial.homogeneousComponent (D - 2) (R_fn i_top) := by
        rw [hR0_top_eq]; exact hndvd_R l₂ hl₂1 hl₂0 hn₂0 hn₂1
      refine orbit3a_T2_not_xy_plus_pair l₁ l₂ hl₁1 hl₂1 (fun q hq => ?_) α₂ hα₂
      obtain ⟨k, hrk, rfl⟩ := hq
      exact d5_m_other_2_diff hD5 hl₁1 hl₁0 hl₂1 hl₂0
        (hPk_eq k hrk) (hPk_eq i_top hr_itop_ne)
        (by simpa [hm2] using (hR_prop k hrk).1)
        (by simpa [hm2] using (hR_prop i_top hr_itop_ne).1)
        (by simpa [hm2] using (hR_prop k hrk).2.trans (hR_prop i_top hr_itop_ne).2.symm)
        hR0_ne hndvd1 hndvd2 (hP_diff k i_top hrk hr_itop_ne)
    · have hm3 : 3 ≤ m_other := hm_ge3
      let scaleHead : F → List (MvPolynomial (Fin 7) F) → List (MvPolynomial (Fin 7) F) := fun c L =>
        match L with
        | [] => []
        | u :: us => (MvPolynomial.C c * u) :: us
      let B_fn : Fin 5 → List (MvPolynomial (Fin 7) F) := fun k =>
        scaleHead (c_o k) ((os k).map fun q => q.1 + MvPolynomial.C q.2)
      have hB_len : ∀ k, r k ≠ 0 → (B_fn k).length = m_other := fun k hrk => by
        obtain ⟨_, _, _, hosl, _⟩ := hspec k hrk
        dsimp only [B_fn]
        cases hosk : os k with
        | nil => simp [hosk] at hosl; omega
        | cons q qs => simp [scaleHead, ← hosl, hosk]
      have hB₀_len : (B_fn i_top).length = m_other := hB_len i_top hr_itop_ne
      have hB_prod : ∀ k, r k ≠ 0 →
          (B_fn k).prod = MvPolynomial.C (c_o k) * ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod :=
        fun k hrk => by
          obtain ⟨_, _, _, hosl, _⟩ := hspec k hrk
          dsimp only [B_fn]
          cases hosk : os k with
          | nil => simp [hosk] at hosl; omega
          | cons q qs => simp [scaleHead, mul_assoc]
      have hB_deg1 : ∀ k, r k ≠ 0 → ∀ u ∈ B_fn k, u.totalDegree = 1 := fun k hrk u hu => by
        obtain ⟨hc_o, _, _, hosl, _, hos_mem, _, _, _⟩ := hspec k hrk
        have hlin_deg : ∀ q ∈ os k, (q.1 + MvPolynomial.C q.2).totalDegree = 1 := fun q hq => by
          have hq' := hos_mem q hq
          rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
            (by rw [MvPolynomial.totalDegree_C, hq'.2.1.totalDegree hq'.2.2.1]; omega),
            hq'.2.1.totalDegree hq'.2.2.1]
        dsimp only [B_fn] at hu
        cases hosk : os k with
        | nil => simp [hosk] at hosl; omega
        | cons q qs =>
          rw [hosk] at hu
          simp only [List.map_cons, scaleHead, List.mem_cons] at hu
          rcases hu with rfl | hu_mem
          · have hq0 := hlin_deg q (by simp [hosk])
            have hq0_ne : q.1 + MvPolynomial.C q.2 ≠ 0 := fun h0 => by simp [h0] at hq0
            rw [totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_o) hq0_ne,
              MvPolynomial.totalDegree_C, zero_add, hq0]
          · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hu_mem
            exact hlin_deg q' (by simp [hosk, hq'])
      have hPk_B : ∀ k, r k ≠ 0 → P k = (B_fn k).prod * R_fn k := fun k hrk => by
        obtain ⟨_, _, _, _, _, _, hPk, _, _⟩ := hspec k hrk
        rw [hPk, hB_prod k hrk, map_mul]
        dsimp only [R_fn]; ring
      have hhom1_aff : ∀ (q : MvPolynomial (Fin 7) F × F), q.1.IsHomogeneous 1 →
          MvPolynomial.homogeneousComponent 1 (q.1 + MvPolynomial.C q.2) = q.1 := fun q hq1 => by
        rw [map_add, MvPolynomial.homogeneousComponent_eq_self hq1,
          (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 7) q.2)).trans
            (ite_eq_right (by decide)), add_zero]
      have hhom1_scaled : ∀ (c : F) (q : MvPolynomial (Fin 7) F × F), q.1.IsHomogeneous 1 →
          MvPolynomial.homogeneousComponent 1 (MvPolynomial.C c * (q.1 + MvPolynomial.C q.2)) =
            MvPolynomial.C c * q.1 := fun c q hq1 => by
        rw [mul_add, ← map_mul, show MvPolynomial.C c * q.1 = c • q.1 by simp [Algebra.smul_def],
          map_add, map_smul, MvPolynomial.homogeneousComponent_eq_self hq1,
          (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 7) (c * q.2))).trans
            (ite_eq_right (by decide)), add_zero, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hB_hom_list : ∀ k, r k ≠ 0 →
          (B_fn k).map (MvPolynomial.homogeneousComponent 1) = scaleHead (c_o k) ((os k).map Prod.fst) :=
        fun k hrk => by
          obtain ⟨_, _, _, hosl, _, hos_mem, _, _, _⟩ := hspec k hrk
          dsimp only [B_fn]
          cases hosk : os k with
          | nil => simp [hosk] at hosl; omega
          | cons q₀ qs =>
            simp only [List.map_cons, scaleHead, List.map_map]
            congr 1
            · exact hhom1_scaled _ q₀ (hos_mem q₀ (by simp [hosk])).2.1
            · apply List.map_congr_left
              intro q hq
              exact hhom1_aff q (hos_mem q (by simp [hosk, hq])).2.1
      have hB_hom_prod : ∀ k, r k ≠ 0 →
          ((B_fn k).map (MvPolynomial.homogeneousComponent 1)).prod = M_other.prod := fun k hrk => by
        obtain ⟨_, _, _, hosl, _, _, _, hco_eq, _⟩ := hspec k hrk
        rw [hB_hom_list k hrk]
        cases hosk : os k with
        | nil => simp [hosk] at hosl; omega
        | cons q₀ qs =>
          rw [← hco_eq, hosk]
          simp [scaleHead, mul_assoc]
      have hB_hom_mem : ∀ k, r k ≠ 0 → ∀ ℓ ∈ (B_fn k).map (MvPolynomial.homogeneousComponent 1),
          ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧ ¬ Associated ℓ (MvPolynomial.X 0) ∧ ¬ Associated ℓ (MvPolynomial.X 1) :=
        fun k hrk ℓ hℓ => by
          obtain ⟨hc_o, _, _, hosl, _, hos_mem, _, _, _⟩ := hspec k hrk
          rw [hB_hom_list k hrk] at hℓ
          cases hosk : os k with
          | nil => simp [hosk] at hosl; omega
          | cons q₀ qs =>
            rw [hosk] at hℓ
            simp only [List.map_cons, scaleHead, List.mem_cons] at hℓ
            rcases hℓ with rfl | hmem
            · obtain ⟨_, hq1, hq0, hqn0, hqn1⟩ := hos_mem q₀ (by simp [hosk])
              have hsc : (MvPolynomial.C (c_o k) * q₀.1).IsHomogeneous 1 := by
                rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]; exact isHomogeneous_smul _ hq1
              have hne : MvPolynomial.C (c_o k) * q₀.1 ≠ 0 :=
                mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc_o) hq0
              have hass : Associated q₀.1 (MvPolynomial.C (c_o k) * q₀.1) :=
                ⟨⟨MvPolynomial.C (c_o k), MvPolynomial.C (c_o k)⁻¹,
                    by rw [← map_mul, mul_inv_cancel₀ hc_o, map_one],
                    by rw [← map_mul, inv_mul_cancel₀ hc_o, map_one]⟩,
                  by simp [mul_comm]⟩
              refine ⟨hsc, hne, fun ha0 => hqn0 (hass.trans ha0), fun ha1 => hqn1 (hass.trans ha1)⟩
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
              exact (hos_mem q (by simp [hosk, hq])).2
      have hPtop : ∀ k, r k ≠ 0 → MvPolynomial.homogeneousComponent D (P k) =
          M_other.prod * (MvPolynomial.C c_base * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy) := by
        intro k hrk
        obtain ⟨hc_o, _, _, hosl, _, _, _, _, _⟩ := hspec k hrk
        have hBtop := affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero (hB_deg1 k hrk)
        simp only [map_one, one_mul, hB_len k hrk] at hBtop
        have hBne : (B_fn k).prod ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hBtop; omega
        have hRk_prop := hR_prop k hrk
        have hRne : R_fn k ≠ 0 := fun h0 => by
          have hcomp := hRk_prop.2
          rw [h0, map_zero] at hcomp
          exact hRtop_ne hcomp.symm
        have hRk_deg_eq : (R_fn k).totalDegree = D - m_other := le_antisymm hRk_prop.1 (by
          by_contra hlt
          have hz := MvPolynomial.homogeneousComponent_eq_zero (D - m_other) (R_fn k) (by omega)
          rw [hRk_prop.2] at hz
          exact hRtop_ne hz)
        have hmul := homogeneousComponent_top_mul (B_fn k).prod (R_fn k)
        rw [hBtop.1, hRk_deg_eq, show m_other + (D - m_other) = D by omega,
          hBtop.2, hB_hom_prod k hrk, hRk_prop.2] at hmul
        rw [hPk_B k hrk, hmul]
      have hcoprime : ∀ ℓ ∈ (B_fn i_top).map (MvPolynomial.homogeneousComponent 1),
          ¬ ℓ ∣ MvPolynomial.homogeneousComponent (D - (B_fn i_top).length) (R_fn i_top) := by
        intro ℓ hℓ
        obtain ⟨h1, h0, hn0, hn1⟩ := hB_hom_mem i_top hr_itop_ne ℓ hℓ
        rw [hB₀_len, (hR_prop i_top hr_itop_ne).2]
        exact hndvd_R ℓ h1 h0 hn0 hn1
      by_cases hnot_single : m_other + 3 ≤ D ∨
          ¬ ∃ g : MvPolynomial (Fin 7) F, ∀ ℓ ∈ (B_fn i_top).map (MvPolynomial.homogeneousComponent 1),
            Associated ℓ g
      · have hnot_single' : (B_fn i_top).length + 3 ≤ D ∨
            ¬ ∃ g : MvPolynomial (Fin 7) F, ∀ ℓ ∈ (B_fn i_top).map (MvPolynomial.homogeneousComponent 1),
              Associated ℓ g := by
          rw [hB₀_len]; exact hnot_single
        have hP_eq : ∀ k, r k ≠ 0 → P k = P i_top := fun k hrk =>
          d5_m_other_ge3_eq (by rw [hB₀_len]; exact hm3) ((hB_len k hrk).trans hB₀_len.symm)
            (by rw [hB₀_len]; omega) (hB_deg1 k hrk) (hB_deg1 i_top hr_itop_ne)
            (hPk_B k hrk) (hPk_B i_top hr_itop_ne)
            (by rw [hB₀_len]; exact (hR_prop k hrk).1)
            (by rw [hB₀_len]; exact (hR_prop i_top hr_itop_ne).1)
            (by rw [hB₀_len]; exact (hR_prop k hrk).2.trans (hR_prop i_top hr_itop_ne).2.symm)
            (by rw [hB₀_len, (hR_prop i_top hr_itop_ne).2]; exact hRtop_ne)
            hcoprime hnot_single' (hP_diff k i_top hrk hr_itop_ne)
            ((hPtop k hrk).trans (hPtop i_top hr_itop_ne).symm)
        refine orbit3a_T2_not_xy_plus_mul_line (0 : MvPolynomial (Fin 7) F) (MvPolynomial.isHomogeneous_zero _ _ _)
          (fun q hq => ?_) α₂ hα₂
        obtain ⟨k, hrk, rfl⟩ := hq
        refine ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
        rw [hP_eq k hrk, sub_self, map_zero, zero_smul, zero_mul, add_zero]
      · push Not at hnot_single
        obtain ⟨hD_lt, g_raw, hg_raw⟩ := hnot_single
        have hvx1 : vx = 1 := by omega
        have hvy1 : vy = 1 := by omega
        have hs1_eq : s = 1 := by dsimp only [s]; omega
        have he0_eq : e = 0 := by dsimp only [e, s]; omega
        have hm_D2 : m_other = D - 2 := by omega
        obtain ⟨hc_o0, _, _, hosl0, _, hos_mem0, _, _, _⟩ := hspec i_top hr_itop_ne
        cases hos0 : os i_top with
        | nil => simp [hos0] at hosl0; omega
        | cons q₀ qs₀ =>
          let g : MvPolynomial (Fin 7) F := q₀.1
          obtain ⟨_, hg1, hg0, hgn0, hgn1⟩ := hos_mem0 q₀ (by simp [hos0])
          have hg_prime : Prime g := mvPolynomial_prime_of_totalDegree_one (hg1.totalDegree hg0)
          have hhead_mem : MvPolynomial.C (c_o i_top) * g ∈
              (B_fn i_top).map (MvPolynomial.homogeneousComponent 1) := by
            rw [hB_hom_list i_top hr_itop_ne, hos0]
            simp [scaleHead, g]
          have hg_assoc_raw : Associated g g_raw := by
            have h1 : Associated g (MvPolynomial.C (c_o i_top) * g) :=
              ⟨⟨MvPolynomial.C (c_o i_top), MvPolynomial.C (c_o i_top)⁻¹,
                  by rw [← map_mul, mul_inv_cancel₀ hc_o0, map_one],
                  by rw [← map_mul, inv_mul_cancel₀ hc_o0, map_one]⟩,
                by simp [mul_comm]⟩
            exact h1.trans (hg_raw _ hhead_mem)
          have hMo_assoc_g : ∀ m ∈ M_other, Associated m g := fun m hm => by
            obtain ⟨hm1, hm0, _, _⟩ := hMo m hm
            have hm_prime : Prime m := mvPolynomial_prime_of_totalDegree_one (hm1.totalDegree hm0)
            have hdvd_B : m ∣ ((B_fn i_top).map (MvPolynomial.homogeneousComponent 1)).prod := by
              rw [hB_hom_prod i_top hr_itop_ne]
              exact List.dvd_prod hm
            obtain ⟨ℓ, hℓmem, hm_dvd_ℓ⟩ := prime_dvd_list_prod hm_prime hdvd_B
            obtain ⟨hℓ1, hℓ0, _, _⟩ := hB_hom_mem i_top hr_itop_ne ℓ hℓmem
            have hℓ_prime : Prime ℓ := mvPolynomial_prime_of_totalDegree_one (hℓ1.totalDegree hℓ0)
            have hma : Associated m ℓ := hm_prime.associated_of_dvd hℓ_prime hm_dvd_ℓ
            exact (hma.trans (hg_raw ℓ hℓmem)).trans hg_assoc_raw.symm
          have hshifts : ∀ k : Fin 5, ∃ (c_g : F) (as_ : List F), r k ≠ 0 →
              c_g ≠ 0 ∧ as_.length = m_other ∧
              ((os k).map fun q => q.1 + MvPolynomial.C q.2).prod =
                MvPolynomial.C c_g * (as_.map fun a => g + MvPolynomial.C a).prod ∧
              ((os k).map Prod.fst).prod = MvPolynomial.C c_g * g ^ m_other := fun k => by
            by_cases hrk : r k ≠ 0
            · obtain ⟨_, _, _, hosl, _, hos_mem, _, _, _⟩ := hspec k hrk
              obtain ⟨c_g, as_, hcg0, hlen, hprod, htop⟩ := os_to_shifts_of_assoc g (os k)
                fun q hq => hMo_assoc_g q.1 (hos_mem q hq).1
              exact ⟨c_g, as_, fun _ => ⟨hcg0, hlen.trans hosl, hprod, by rw [← hosl]; exact htop⟩⟩
            · exact ⟨1, [], fun h => absurd h hrk⟩
          choose c_g as_fn hsh using hshifts
          let c_top_g : F := c_o i_top * c_g i_top
          have hc_top_g : c_top_g ≠ 0 := mul_ne_zero (hspec i_top hr_itop_ne).1 (hsh i_top hr_itop_ne).1
          have hcg_eq : ∀ k, r k ≠ 0 → c_o k * c_g k = c_top_g := fun k hrk => by
            have hk_eq : MvPolynomial.C (c_o k * c_g k) * g ^ m_other = M_other.prod := by
              rw [map_mul, mul_assoc, ← (hsh k hrk).2.2.2]
              exact (hspec k hrk).2.2.2.2.2.2.2.1
            have hi_eq : MvPolynomial.C c_top_g * g ^ m_other = M_other.prod := by
              dsimp only [c_top_g]
              rw [map_mul, mul_assoc, ← (hsh i_top hr_itop_ne).2.2.2]
              exact (hspec i_top hr_itop_ne).2.2.2.2.2.2.2.1
            have hzero : MvPolynomial.C (c_o k * c_g k - c_top_g) * g ^ m_other = 0 := by
              rw [map_sub, sub_mul, hk_eq, hi_eq, sub_self]
            have hC0 : (MvPolynomial.C (c_o k * c_g k - c_top_g) : MvPolynomial (Fin 7) F) = 0 :=
              (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero m_other hg0)
            exact sub_eq_zero.mp (by simpa using congrArg (MvPolynomial.eval 0) hC0)
          let c_all : F := c_base * c_top_g
          have hc_all : c_all ≠ 0 := mul_ne_zero hc_base hc_top_g
          have hP_one : ∀ k : Fin 5, ∃ (L : MvPolynomial (Fin 7) F) (d : F), r k ≠ 0 →
              L.IsHomogeneous 1 ∧
              P k = MvPolynomial.C c_all *
                ((MvPolynomial.X 0 * MvPolynomial.X 1 + L + MvPolynomial.C d) *
                  ((as_fn k).map fun a => g + MvPolynomial.C a).prod) := fun k => by
            by_cases hrk : r k ≠ 0
            · obtain ⟨_, hpsl, hexl, _, hpsh, _, hPk, _, _⟩ := hspec k hrk
              obtain ⟨p1, hps_c⟩ := list_len1 (ps k) (hpsl.trans hs1_eq)
              have hex_nil : ex k = [] := List.length_eq_zero_iff.mp (hexl.trans he0_eq)
              refine ⟨p1.1, p1.2, fun _ => ⟨hpsh p1 (by simp [hps_c]), ?_⟩⟩
              rw [hPk, hps_c, hex_nil, (hsh k hrk).2.2.1]
              dsimp only [c_all]
              rw [← hcg_eq k hrk]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul]
              ring
            · exact ⟨0, 0, fun h => absurd h hrk⟩
          choose L_fn d_fn hP_one_spec using hP_one
          refine orbit3a_T2_not_xy_plus_mul_line (0 : MvPolynomial (Fin 7) F) (MvPolynomial.isHomogeneous_zero _ _ _)
            (fun q hq => ?_) α₂ hα₂
          obtain ⟨k, hrk, rfl⟩ := hq
          have hdiff_in : ((MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn k + MvPolynomial.C (d_fn k)) *
                ((as_fn k).map fun a => g + MvPolynomial.C a).prod -
              (MvPolynomial.X 0 * MvPolynomial.X 1 + L_fn i_top + MvPolynomial.C (d_fn i_top)) *
                ((as_fn i_top).map fun a => g + MvPolynomial.C a).prod).totalDegree ≤ 2 := by
            set inner : MvPolynomial (Fin 7) F := _ - _
            by_cases hi0 : inner = 0
            · simp [hi0]
            · have hm := totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_all) hi0
              have hsub : P k - P i_top = MvPolynomial.C c_all * inner := by
                rw [(hP_one_spec k hrk).2, (hP_one_spec i_top hr_itop_ne).2]; ring
              rw [← hsub, MvPolynomial.totalDegree_C, zero_add] at hm
              rw [← hm]; exact hP_diff k i_top hrk hr_itop_ne
          obtain ⟨c, hc⟩ := d5_m_xy_2_one_class_diff hD5 (hP_one_spec k hrk).1 (hP_one_spec i_top hr_itop_ne).1
            hg1 hg0 hgn0 hgn1 ((hsh k hrk).2.1.trans hm_D2) ((hsh i_top hr_itop_ne).2.1.trans hm_D2) hdiff_in
          refine ⟨c_all * c, 0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
          have hsc : ∀ x : MvPolynomial (Fin 7) F, MvPolynomial.C c_all * x = c_all • x := fun x => by
            simp [Algebra.smul_def]
          rw [(hP_one_spec k hrk).2, (hP_one_spec i_top hr_itop_ne).2, ← mul_sub, hsc, map_smul]
          dsimp only [g] at *
          rw [hc, smul_smul, zero_mul, add_zero]

private lemma factor_hom_deg2_list {F : Type*} [Field F]
    (L : List (MvPolynomial (Fin 7) F)) (hL_ne : ∀ u ∈ L, u ≠ 0)
    (hL_deg2 : ∀ u ∈ L, u.totalDegree ≤ 2)
    (hL_xy : ∀ u ∈ L, u.totalDegree = 2 → ∃ α : F, α ≠ 0 ∧
      MvPolynomial.homogeneousComponent 2 u = α • (MvPolynomial.X 0 * MvPolynomial.X 1)) :
    ∃ (c : F) (M : List (MvPolynomial (Fin 7) F)),
      c ≠ 0 ∧ (∀ ℓ ∈ M, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0) ∧
      M.length = L.prod.totalDegree ∧
      MvPolynomial.homogeneousComponent L.prod.totalDegree L.prod = MvPolynomial.C c * M.prod := by
  induction L with
  | nil => exact ⟨1, [], one_ne_zero, by simp, by simp, by simp⟩
  | cons u L ih =>
    have hu0 : u ≠ 0 := hL_ne u (by simp)
    have hL0 : ∀ w ∈ L, w ≠ 0 := fun w hw => hL_ne w (by simp [hw])
    have hLp : L.prod ≠ 0 := List.prod_ne_zero fun hmem => hL0 0 hmem rfl
    obtain ⟨c, M, hc0, hM, hM_len, hM_top⟩ := ih hL0
      (fun w hw => hL_deg2 w (by simp [hw])) (fun w hw h2 => hL_xy w (by simp [hw]) h2)
    have htop := homogeneousComponent_top_mul u L.prod
    rw [List.prod_cons, totalDegree_mul_eq hu0 hLp]
    rcases Nat.lt_trichotomy u.totalDegree 1 with h0 | h1 | hgt1
    · have hu_d0 : u.totalDegree = 0 := by omega
      have huC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_d0
      have huc0 : u.coeff 0 ≠ 0 := fun h0' => hu0 (by rw [huC, h0', map_zero])
      refine ⟨u.coeff 0 * c, M, mul_ne_zero huc0 hc0, hM, by omega, ?_⟩
      rw [htop, hM_top, hu_d0]
      nth_rw 1 [huC]
      rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C (Fin 7) (u.coeff 0)), map_mul]
      ring
    · have hu1_hom : (MvPolynomial.homogeneousComponent 1 u).IsHomogeneous 1 :=
        MvPolynomial.homogeneousComponent_isHomogeneous 1 u
      have hu1_ne : MvPolynomial.homogeneousComponent 1 u ≠ 0 := by
        have := homogeneousComponent_top_ne_zero hu0; rwa [h1] at this
      refine ⟨c, MvPolynomial.homogeneousComponent 1 u :: M, hc0, fun ℓ hℓ => ?_,
        by simp [hM_len, h1]; omega, ?_⟩
      · rcases List.mem_cons.mp hℓ with rfl | hℓM
        · exact ⟨hu1_hom, hu1_ne⟩
        · exact hM ℓ hℓM
      · rw [htop, hM_top, h1, List.prod_cons]; ring
    · have hu2 : u.totalDegree = 2 := by have := hL_deg2 u (by simp); omega
      obtain ⟨α, hα0, hα⟩ := hL_xy u (by simp) hu2
      refine ⟨α * c, MvPolynomial.X 0 :: MvPolynomial.X 1 :: M, mul_ne_zero hα0 hc0, fun ℓ hℓ => ?_,
        by simp [hM_len, hu2]; omega, ?_⟩
      · rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · exact ⟨MvPolynomial.isHomogeneous_X F 0, MvPolynomial.X_ne_zero 0⟩
        · rcases List.mem_cons.mp hℓ' with rfl | hℓM
          · exact ⟨MvPolynomial.isHomogeneous_X F 1, MvPolynomial.X_ne_zero 1⟩
          · exact hM ℓ hℓM
      · rw [htop, hM_top, hu2, hα, List.prod_cons, List.prod_cons, map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring

private lemma orbit3a_five_decomp_pack {F : Type*} [Field F] {D : ℕ}
    {S : CircuitSeq F (Fin 7) 5} (hu_ne : ∀ i : Fin 5, ∀ u ∈ S.factors i, u ≠ 0)
    {r : Fin 5 → F} {k : Fin 5} (hrk : r k ≠ 0)
    (P_k : MvPolynomial (Fin 7) F) (hPk : P_k = (r k)⁻¹ • S.q k)
    (hqk_deg : (S.q k).totalDegree = D)
    {c_base_full : F} (hc_bf : c_base_full ≠ 0) {vx vy : ℕ}
    {M₀ M_other : List (MvPolynomial (Fin 7) F)}
    (hM₀ : ∀ ℓ ∈ M₀, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0)
    (hMo : ∀ ℓ ∈ M_other, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧
      ¬ Associated ℓ (MvPolynomial.X 0) ∧ ¬ Associated ℓ (MvPolynomial.X 1))
    (hMo_rev : ∀ ℓ ∈ M₀, ¬ Associated ℓ (MvPolynomial.X 0) → ¬ Associated ℓ (MvPolynomial.X 1) → ℓ ∈ M_other)
    (hQD_split : MvPolynomial.homogeneousComponent D (S.q k) =
      MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy * M_other.prod)
    (hfac_deg2 : ∀ u ∈ S.factors k, u.totalDegree ≤ 2)
    (hfac_xy : ∀ u ∈ S.factors k, u.totalDegree = 2 → ∃ α : F, α ≠ 0 ∧
      MvPolynomial.homogeneousComponent 2 u = α • (MvPolynomial.X 0 * MvPolynomial.X 1))
    (hfac_dvd : ∀ u ∈ S.factors k, u.totalDegree = 1 →
      ∃ ℓ ∈ M₀, Associated (MvPolynomial.homogeneousComponent 1 u) ℓ)
    (hk01_deg1 : (∀ k' : Fin 5, r k' ≠ 0) → (k = 0 ∨ k = 1) → ∀ u ∈ S.factors k, u.totalDegree ≤ 1) :
    ∃ (c_o : F) (ps : List (MvPolynomial (Fin 7) F × F)) (ex : List F)
      (os : List (MvPolynomial (Fin 7) F × F)),
      c_o ≠ 0 ∧ ps.length = min vx vy ∧ ex.length = vx + vy - 2 * min vx vy ∧
      os.length = M_other.length ∧ (∀ pr ∈ ps, pr.1.IsHomogeneous 1) ∧
      (∀ q ∈ os, q.1 ∈ M_other ∧ q.1.IsHomogeneous 1 ∧ q.1 ≠ 0 ∧
        ¬ Associated q.1 (MvPolynomial.X 0) ∧ ¬ Associated q.1 (MvPolynomial.X 1)) ∧
      P_k = MvPolynomial.C (c_base_full * c_o) *
        (ps.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
        (ex.map fun γ => (if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0) + MvPolynomial.C γ).prod *
        (os.map fun q => q.1 + MvPolynomial.C q.2).prod ∧
      MvPolynomial.C c_o * (os.map Prod.fst).prod = M_other.prod ∧
      ((∀ k' : Fin 5, r k' ≠ 0) → (k = 0 ∨ k = 1) → ∀ pr ∈ ps, evalXY0 F pr.1 = 0) := by
  classical
  obtain ⟨c, ps, xs, ys, os, hc0, hps_hom, hos_prop, hps_nil, hprod⟩ :=
    factor_list_decomp_xy M₀ hM₀ (S.factors k) (hu_ne k) hfac_deg2 hfac_xy hfac_dvd
  rw [← S.q_eq k] at hprod
  have hps_top := quad_list_top ps hps_hom
  have hxs_deg1 : ∀ u ∈ xs.map fun α => (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) + MvPolynomial.C α,
      u.totalDegree = 1 := fun u hu => by
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 7) F).totalDegree = 1 :=
      (MvPolynomial.isHomogeneous_X F 0).totalDegree (MvPolynomial.X_ne_zero 0)
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rw [MvPolynomial.totalDegree_C, hX]; omega), hX]
  have hys_deg1 : ∀ u ∈ ys.map fun β => (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) + MvPolynomial.C β,
      u.totalDegree = 1 := fun u hu => by
    obtain ⟨β, _, rfl⟩ := List.mem_map.mp hu
    have hX : (MvPolynomial.X 1 : MvPolynomial (Fin 7) F).totalDegree = 1 :=
      (MvPolynomial.isHomogeneous_X F 1).totalDegree (MvPolynomial.X_ne_zero 1)
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rw [MvPolynomial.totalDegree_C, hX]; omega), hX]
  have hos_deg1 : ∀ u ∈ os.map fun q => q.1 + MvPolynomial.C q.2, u.totalDegree = 1 := fun u hu => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    have hq' := hos_prop q hq
    have hq1 : q.1.totalDegree = 1 := hq'.2.1.totalDegree hq'.2.2.1
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by rw [MvPolynomial.totalDegree_C, hq1]; omega), hq1]
  have hxs_top := affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero hxs_deg1
  have hys_top := affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero hys_deg1
  have hos_top := affine_list_top (F := F) (V := Fin 7) (c := 1) one_ne_zero hos_deg1
  simp only [map_one, one_mul, List.length_map] at hxs_top hys_top hos_top
  have hxs_hom1 : ∀ α : F, MvPolynomial.homogeneousComponent 1 (MvPolynomial.X 0 + MvPolynomial.C α :
      MvPolynomial (Fin 7) F) = MvPolynomial.X 0 := fun α => by
    rw [map_add, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X F 0),
      (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 7) α)).trans
        (ite_eq_right (by decide)), add_zero]
  have hys_hom1 : ∀ β : F, MvPolynomial.homogeneousComponent 1 (MvPolynomial.X 1 + MvPolynomial.C β :
      MvPolynomial (Fin 7) F) = MvPolynomial.X 1 := fun β => by
    rw [map_add, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X F 1),
      (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 7) β)).trans
        (ite_eq_right (by decide)), add_zero]
  have hos_hom1 : ∀ q : MvPolynomial (Fin 7) F × F, q.1.IsHomogeneous 1 →
      MvPolynomial.homogeneousComponent 1 (q.1 + MvPolynomial.C q.2) = q.1 := fun q hq1 => by
    rw [map_add, MvPolynomial.homogeneousComponent_eq_self hq1,
      (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 7) q.2)).trans
        (ite_eq_right (by decide)), add_zero]
  have hxs_prod_hom : ((xs.map fun α => (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) + MvPolynomial.C α).map
      (MvPolynomial.homogeneousComponent 1)).prod = MvPolynomial.X 0 ^ xs.length := by
    have hmap : ((xs.map fun α => (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) + MvPolynomial.C α).map
        (MvPolynomial.homogeneousComponent 1)) = List.replicate xs.length (MvPolynomial.X 0) :=
      List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨α, _, rfl⟩ := List.mem_map.mp hy
        exact hxs_hom1 α⟩
    rw [hmap, List.prod_replicate]
  have hys_prod_hom : ((ys.map fun β => (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) + MvPolynomial.C β).map
      (MvPolynomial.homogeneousComponent 1)).prod = MvPolynomial.X 1 ^ ys.length := by
    have hmap : ((ys.map fun β => (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) + MvPolynomial.C β).map
        (MvPolynomial.homogeneousComponent 1)) = List.replicate ys.length (MvPolynomial.X 1) :=
      List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨β, _, rfl⟩ := List.mem_map.mp hy
        exact hys_hom1 β⟩
    rw [hmap, List.prod_replicate]
  have hos_prod_hom : ((os.map fun q => q.1 + MvPolynomial.C q.2).map
      (MvPolynomial.homogeneousComponent 1)).prod = (os.map Prod.fst).prod := by
    congr 1; rw [List.map_map]
    exact List.map_congr_left fun q hq => hos_hom1 q (hos_prop q hq).2.1
  rw [hxs_prod_hom] at hxs_top
  rw [hys_prod_hom] at hys_top
  rw [hos_prod_hom] at hos_top
  set A : MvPolynomial (Fin 7) F := (ps.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod
  set B : MvPolynomial (Fin 7) F := (xs.map fun α => MvPolynomial.X 0 + MvPolynomial.C α).prod
  set G : MvPolynomial (Fin 7) F := (ys.map fun β => MvPolynomial.X 1 + MvPolynomial.C β).prod
  set H : MvPolynomial (Fin 7) F := (os.map fun q => q.1 + MvPolynomial.C q.2).prod
  have hAne : A ≠ 0 := List.prod_ne_zero fun h0 => by
    obtain ⟨pr, _, hpr⟩ := List.mem_map.mp h0
    have h0' := congrArg (MvPolynomial.homogeneousComponent 2) hpr
    have hpr1 := hps_hom pr (by assumption)
    rw [add_assoc, map_add, map_add, MvPolynomial.homogeneousComponent_eq_self
        ((MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 1)),
      (MvPolynomial.homogeneousComponent_of_mem hpr1).trans (ite_eq_right (by decide)),
      (MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 7) pr.2)).trans
        (ite_eq_right (by decide)), add_zero, add_zero, map_zero] at h0'
    exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1) h0'
  have hBne : B ≠ 0 := List.prod_ne_zero fun h0 => absurd (hxs_deg1 0 h0) (by simp)
  have hGne : G ≠ 0 := List.prod_ne_zero fun h0 => absurd (hys_deg1 0 h0) (by simp)
  have hHne : H ≠ 0 := List.prod_ne_zero fun h0 => absurd (hos_deg1 0 h0) (by simp)
  have hCB : MvPolynomial.C c * A ≠ 0 := mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc0) hAne
  have hCBG : MvPolynomial.C c * A * B ≠ 0 := mul_ne_zero hCB hBne
  have hCBGH : MvPolynomial.C c * A * B * G ≠ 0 := mul_ne_zero hCBG hGne
  have hdeg_sum : 2 * ps.length + xs.length + ys.length + os.length = D := by
    rw [← hqk_deg, hprod, totalDegree_mul_eq hCBGH hHne, totalDegree_mul_eq hCBG hGne,
      totalDegree_mul_eq hCB hBne, totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc0) hAne,
      MvPolynomial.totalDegree_C, zero_add, hps_top.1, hxs_top.1, hys_top.1, hos_top.1]
  have htop_prod : MvPolynomial.homogeneousComponent D (S.q k) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (ps.length + xs.length) *
        MvPolynomial.X 1 ^ (ps.length + ys.length) * (os.map Prod.fst).prod := by
    rw [← hdeg_sum, hprod]
    have hm1 := homogeneousComponent_top_mul (MvPolynomial.C c * A * B * G) H
    have hm2 := homogeneousComponent_top_mul (MvPolynomial.C c * A * B) G
    have hm3 := homogeneousComponent_top_mul (MvPolynomial.C c * A) B
    have hm4 := homogeneousComponent_top_mul (MvPolynomial.C c) A
    rw [totalDegree_mul_eq hCBG hGne, totalDegree_mul_eq hCB hBne,
      totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc0) hAne, MvPolynomial.totalDegree_C, zero_add,
      hps_top.1, hxs_top.1, hys_top.1, hos_top.1] at hm1
    rw [totalDegree_mul_eq hCB hBne,
      totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc0) hAne, MvPolynomial.totalDegree_C, zero_add,
      hps_top.1, hxs_top.1, hys_top.1] at hm2
    rw [totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc0) hAne, MvPolynomial.totalDegree_C, zero_add,
      hps_top.1, hxs_top.1] at hm3
    rw [MvPolynomial.totalDegree_C, zero_add, hps_top.1,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C (Fin 7) c), hps_top.2] at hm4
    rw [hm1, hm2, hm3, hm4, hxs_top.2, hys_top.2, hos_top.2]
    rw [pow_add, pow_add]; ring
  have heq_split : MvPolynomial.C c * MvPolynomial.X 0 ^ (ps.length + xs.length) *
      MvPolynomial.X 1 ^ (ps.length + ys.length) * (os.map Prod.fst).prod =
      MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy * M_other.prod := by
    rw [← htop_prod, hQD_split]
  have hx_eq : ps.length + xs.length = vx := by
    refine prime_pow_eq_cancel (MvPolynomial.isHomogeneous_X F 0) (MvPolynomial.X_ne_zero 0)
      hc0 (mul_ne_zero hrk hc_bf) (L₁ := List.replicate (ps.length + ys.length) (MvPolynomial.X 1) ++ os.map Prod.fst)
      (L₂ := List.replicate vy (MvPolynomial.X 1) ++ M_other) ?_ ?_ ?_
    · intro q hq
      rcases List.mem_append.mp hq with hrep | hos'
      · rw [List.mem_replicate.mp hrep |>.2]
        exact ⟨MvPolynomial.isHomogeneous_X F 1, MvPolynomial.X_ne_zero 1,
          fun h => not_associated_X0_X1 h.symm⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hos'
        have h' := hos_prop q' hq'
        exact ⟨h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
    · intro q hq
      rcases List.mem_append.mp hq with hrep | hm'
      · rw [List.mem_replicate.mp hrep |>.2]
        exact ⟨MvPolynomial.isHomogeneous_X F 1, MvPolynomial.X_ne_zero 1,
          fun h => not_associated_X0_X1 h.symm⟩
      · have h' := hMo q hm'
        exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
    · simp only [List.prod_append, List.prod_replicate]
      calc MvPolynomial.C c * MvPolynomial.X 0 ^ (ps.length + xs.length) *
              (MvPolynomial.X 1 ^ (ps.length + ys.length) * (os.map Prod.fst).prod)
          = MvPolynomial.C c * MvPolynomial.X 0 ^ (ps.length + xs.length) *
              MvPolynomial.X 1 ^ (ps.length + ys.length) * (os.map Prod.fst).prod := by ring
        _ = MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 0 ^ vx *
              MvPolynomial.X 1 ^ vy * M_other.prod := heq_split
        _ = MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 0 ^ vx *
              (MvPolynomial.X 1 ^ vy * M_other.prod) := by ring
  have hy_eq : ps.length + ys.length = vy := by
    refine prime_pow_eq_cancel (MvPolynomial.isHomogeneous_X F 1) (MvPolynomial.X_ne_zero 1)
      hc0 (mul_ne_zero hrk hc_bf) (L₁ := List.replicate (ps.length + xs.length) (MvPolynomial.X 0) ++ os.map Prod.fst)
      (L₂ := List.replicate vx (MvPolynomial.X 0) ++ M_other) ?_ ?_ ?_
    · intro q hq
      rcases List.mem_append.mp hq with hrep | hos'
      · rw [List.mem_replicate.mp hrep |>.2]
        exact ⟨MvPolynomial.isHomogeneous_X F 0, MvPolynomial.X_ne_zero 0, not_associated_X0_X1⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hos'
        have h' := hos_prop q' hq'
        exact ⟨h'.2.1, h'.2.2.1, h'.2.2.2.2⟩
    · intro q hq
      rcases List.mem_append.mp hq with hrep | hm'
      · rw [List.mem_replicate.mp hrep |>.2]
        exact ⟨MvPolynomial.isHomogeneous_X F 0, MvPolynomial.X_ne_zero 0, not_associated_X0_X1⟩
      · have h' := hMo q hm'
        exact ⟨h'.1, h'.2.1, h'.2.2.2⟩
    · simp only [List.prod_append, List.prod_replicate]
      calc MvPolynomial.C c * MvPolynomial.X 1 ^ (ps.length + ys.length) *
              (MvPolynomial.X 0 ^ (ps.length + xs.length) * (os.map Prod.fst).prod)
          = MvPolynomial.C c * MvPolynomial.X 0 ^ (ps.length + xs.length) *
              MvPolynomial.X 1 ^ (ps.length + ys.length) * (os.map Prod.fst).prod := by ring
        _ = MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 0 ^ vx *
              MvPolynomial.X 1 ^ vy * M_other.prod := heq_split
        _ = MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 1 ^ vy *
              (MvPolynomial.X 0 ^ vx * M_other.prod) := by ring
  have hxy_ne : (MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy : MvPolynomial (Fin 7) F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero vx (MvPolynomial.X_ne_zero 0)) (pow_ne_zero vy (MvPolynomial.X_ne_zero 1))
  have hos_mul_eq : MvPolynomial.C c * (os.map Prod.fst).prod =
      MvPolynomial.C (r k * c_base_full) * M_other.prod := by
    apply mul_left_cancel₀ hxy_ne
    calc MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy * (MvPolynomial.C c * (os.map Prod.fst).prod)
        = MvPolynomial.C c * MvPolynomial.X 0 ^ (ps.length + xs.length) *
            MvPolynomial.X 1 ^ (ps.length + ys.length) * (os.map Prod.fst).prod := by
            rw [hx_eq, hy_eq]; ring
      _ = MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 0 ^ vx *
            MvPolynomial.X 1 ^ vy * M_other.prod := heq_split
      _ = MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy *
            (MvPolynomial.C (r k * c_base_full) * M_other.prod) := by ring
  let c_o : F := (r k * c_base_full)⁻¹ * c
  have hrc0 : r k * c_base_full ≠ 0 := mul_ne_zero hrk hc_bf
  have hc_o : c_o ≠ 0 := mul_ne_zero (inv_ne_zero hrc0) hc0
  have hco_eq : MvPolynomial.C c_o * (os.map Prod.fst).prod = M_other.prod := by
    have hmul := congrArg (fun p : MvPolynomial (Fin 7) F => MvPolynomial.C (r k * c_base_full)⁻¹ * p) hos_mul_eq
    dsimp only [c_o]
    rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hrc0, map_one, one_mul] at hmul
    exact hmul
  have hos_len : os.length = M_other.length := by
    have hsum_one : ∀ (L : List (MvPolynomial (Fin 7) F)),
        (∀ x ∈ L, x.totalDegree = 1) → (L.map MvPolynomial.totalDegree).sum = L.length := fun L hL => by
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, hL x (by simp),
          ih fun y hy => hL y (by simp [hy])]
        omega
    have h1 : (os.map Prod.fst).prod.totalDegree = os.length := by
      have hne : ∀ m ∈ os.map Prod.fst, m ≠ 0 := fun m hm => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (hos_prop q hq).2.2.1
      rw [totalDegree_list_prod_eq _ hne]
      have hsum : ((os.map Prod.fst).map MvPolynomial.totalDegree).sum = (os.map Prod.fst).length :=
        hsum_one (os.map Prod.fst) fun m hm => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
          exact (hos_prop q hq).2.1.totalDegree (hos_prop q hq).2.2.1
      simpa using hsum
    have h2 : M_other.prod.totalDegree = M_other.length := by
      have hne : ∀ m ∈ M_other, m ≠ 0 := fun m hm => (hMo m hm).2.1
      rw [totalDegree_list_prod_eq _ hne]
      exact hsum_one M_other fun m hm => (hMo m hm).1.totalDegree (hMo m hm).2.1
    have hne_o : (os.map Prod.fst).prod ≠ 0 := List.prod_ne_zero fun h0 => by
      obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0; exact (hos_prop q hq).2.2.1 hq0
    have htd := congrArg MvPolynomial.totalDegree hco_eq
    rw [totalDegree_mul_eq (MvPolynomial.C_ne_zero.mpr hc_o) hne_o, MvPolynomial.totalDegree_C,
      zero_add, h1, h2] at htd
    exact htd
  obtain ⟨zp, ex, hzp_len, hex_len, hzp_hom, hzp_eval, hpair_prod⟩ := pair_xs_ys_canonical xs ys
  have hle_iff : xs.length ≤ ys.length ↔ vx ≤ vy := by omega
  refine ⟨c_o, ps ++ zp, ex, os, hc_o, by simp [hzp_len]; omega, by simp [hex_len]; omega, hos_len,
    fun pr hpr => ?_, fun q hq => ?_, ?_, hco_eq, fun hall hk01 pr hpr => ?_⟩
  · rcases List.mem_append.mp hpr with h1 | h2
    · exact hps_hom pr h1
    · exact hzp_hom pr h2
  · have hq' := hos_prop q hq
    exact ⟨hMo_rev q.1 hq'.1 hq'.2.2.2.1 hq'.2.2.2.2, hq'.2⟩
  · have hcinv : (r k)⁻¹ * c = c_base_full * c_o := by
      dsimp only [c_o]
      field_simp [hrk, hc_bf]
    have hif_eq : (if xs.length ≤ ys.length then (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) else MvPolynomial.X 0) =
        if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0 := by simp only [hle_iff]
    rw [hPk, hprod]
    calc (r k)⁻¹ • (MvPolynomial.C c * A * B * G * H)
        = MvPolynomial.C ((r k)⁻¹ * c) * A * (B * G) * H := by
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
      _ = MvPolynomial.C (c_base_full * c_o) * A *
            ((zp.map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
              (ex.map fun γ => (if xs.length ≤ ys.length then MvPolynomial.X 1 else MvPolynomial.X 0) +
                MvPolynomial.C γ).prod) * H := by rw [hcinv, hpair_prod]
      _ = MvPolynomial.C (c_base_full * c_o) *
            ((ps ++ zp).map fun pr => MvPolynomial.X 0 * MvPolynomial.X 1 + pr.1 + MvPolynomial.C pr.2).prod *
            (ex.map fun γ => (if vx ≤ vy then MvPolynomial.X 1 else MvPolynomial.X 0) + MvPolynomial.C γ).prod *
            H := by rw [hif_eq, List.map_append, List.prod_append]; ring
  · rw [hps_nil (hk01_deg1 hall hk01), List.nil_append] at hpr
    exact hzp_eval pr hpr

private lemma orbit3a_five_rDot_span {F : Type*} [Field F]
    (r : Fin 5 → F) (i_top : Fin 5) (hr_top : r i_top = 1)
    (v : Fin 4 → Fin 5 → F) (hv_li : LinearIndependent F v)
    (hvr : ∀ j : Fin 4, ∑ k : Fin 5, v j k * r k = 0) :
    ∀ k : Fin 5, Pi.single k (1 : F) - r k • Pi.single i_top (1 : F) ∈ Submodule.span F (Set.range v) := by
  let rDot : (Fin 5 → F) →ₗ[F] F :=
    { toFun := fun w => ∑ k : Fin 5, r k * w k
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.mul_sum, mul_left_comm] }
  have hrDot_ne : rDot ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f => f (Pi.single i_top 1)) h0
    dsimp only [rDot, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h1
    rw [Finset.sum_eq_single i_top] at h1
    · simp [hr_top] at h1
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ i_top) h
  have hrDot_rng : Module.finrank F (LinearMap.range rDot) = 1 := by
    refine le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_self F)) ?_
    have hne_bot : LinearMap.range rDot ≠ ⊥ := fun hbot => hrDot_ne (LinearMap.range_eq_bot.mp hbot)
    by_contra hlt
    have hz : Module.finrank F (LinearMap.range rDot) = 0 := by omega
    exact hne_bot (Submodule.finrank_eq_zero.mp hz)
  have hrDot_ker_dim : Module.finrank F (LinearMap.ker rDot) = 4 := by
    have := LinearMap.finrank_range_add_finrank_ker rDot
    have hdom : Module.finrank F (Fin 5 → F) = 5 := Module.finrank_fintype_fun_eq_card F
    omega
  have hv_rDot : ∀ j : Fin 4, v j ∈ LinearMap.ker rDot := fun j => by
    rw [LinearMap.mem_ker]
    dsimp only [rDot, LinearMap.coe_mk, AddHom.coe_mk]
    simpa [mul_comm] using hvr j
  have hspan_eq_ker : Submodule.span F (Set.range v) = LinearMap.ker rDot :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_rDot))
      (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, hrDot_ker_dim])
  intro k
  rw [hspan_eq_ker, LinearMap.mem_ker]
  dsimp only [rDot, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  have hev : ∀ i : Fin 5, ∑ m : Fin 5, r m * ((Pi.single i (1 : F) : Fin 5 → F) m) = r i := fun i => by
    rw [Finset.sum_eq_single i (fun m _ hm => by simp [Pi.single_eq_of_ne hm])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have hev2 : ∑ m : Fin 5, r m * (r k * ((Pi.single i_top (1 : F) : Fin 5 → F) m)) = r k := by
    calc ∑ m : Fin 5, r m * (r k * ((Pi.single i_top (1 : F) : Fin 5 → F) m))
        = r k * ∑ m : Fin 5, r m * ((Pi.single i_top (1 : F) : Fin 5 → F) m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = r k * r i_top := by rw [hev i_top]
      _ = r k := by rw [hr_top, mul_one]
  rw [hev k, hev2, sub_self]

private lemma orbit3a_five_rank4_setup {F : Type*} [Field F] {D : ℕ} (hD3 : 3 ≤ D)
    (S : CircuitSeq F (Fin 7) 5) (hq_ne : ∀ i : Fin 5, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree)
    (i_top : Fin 5) (hD_eq : (S.q i_top).totalDegree = D)
    (aff : Fin 4 → MvPolynomial (Fin 7) F) (v : Fin 4 → Fin 5 → F)
    (haff_deg : ∀ j, (aff j).totalDegree ≤ 1)
    (hv_eq : ∀ j, orbit3aCoordFun F j = aff j + ∑ i : Fin 5, v j i • S.q i)
    (hv_li : LinearIndependent F v) :
    ∃ r : Fin 5 → F, r i_top = 1 ∧
      (∀ k : Fin 5, MvPolynomial.homogeneousComponent D (S.q k) =
        r k • MvPolynomial.homogeneousComponent D (S.q i_top)) ∧
      (∀ k : Fin 5, r k = 0 → ∃ d : Fin 4 → F, Pi.single k 1 = ∑ j : Fin 4, d j • v j) ∧
      (∀ j : Fin 4, ∑ k : Fin 5, v j k * r k = 0) ∧
      (∀ k : Fin 5, Pi.single k 1 - r k • Pi.single i_top (1 : F) ∈ Submodule.span F (Set.range v)) ∧
      (∀ d, 3 ≤ d → ∀ k : Fin 5, MvPolynomial.homogeneousComponent d (S.q k) =
        r k • MvPolynomial.homogeneousComponent d (S.q i_top)) := by
  have hQ_zero : ∀ d, 3 ≤ d → ∀ j : Fin 4, ∑ k : Fin 5, v j k • MvPolynomial.homogeneousComponent d (S.q k) = 0 :=
    fun d hd j => by
      have h0T := MvPolynomial.homogeneousComponent_eq_zero d (orbit3aCoordFun F j)
        (lt_of_le_of_lt (orbit3aCoordFun_isHomogeneous_two F j).totalDegree_le (by omega))
      have h0aff := MvPolynomial.homogeneousComponent_eq_zero d (aff j)
        (lt_of_le_of_lt (haff_deg j) (by omega))
      have hcongr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) d) (hv_eq j)
      rw [h0T, map_add, h0aff, zero_add, map_sum] at hcongr
      simp_rw [map_smul] at hcongr
      exact hcongr.symm
  have hQD_ne : MvPolynomial.homogeneousComponent D (S.q i_top) ≠ 0 := by
    rw [← hD_eq]; exact homogeneousComponent_top_ne_zero (hq_ne i_top).1
  obtain ⟨r, hr_top, hr_eq, hr_zero⟩ := fin5_kernel_rank_four_fact
    (fun k => MvPolynomial.homogeneousComponent D (S.q k)) i_top hQD_ne v hv_li (hQ_zero D hD3)
  have hvr : ∀ j : Fin 4, ∑ k : Fin 5, v j k * r k = 0 := fun j => by
    have hsum_eq : (∑ k : Fin 5, v j k * r k) • MvPolynomial.homogeneousComponent D (S.q i_top) = 0 := by
      calc (∑ k : Fin 5, v j k * r k) • MvPolynomial.homogeneousComponent D (S.q i_top)
          = ∑ k : Fin 5, v j k • (r k • MvPolynomial.homogeneousComponent D (S.q i_top)) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
        _ = ∑ k : Fin 5, v j k • MvPolynomial.homogeneousComponent D (S.q k) :=
            Finset.sum_congr rfl fun k _ => by rw [hr_eq k]
        _ = 0 := hQ_zero D hD3 j
    exact (smul_eq_zero.mp hsum_eq).resolve_right hQD_ne
  have hw_mem_span := orbit3a_five_rDot_span r i_top hr_top v hv_li hvr
  have hQd_all : ∀ d, 3 ≤ d → ∀ k : Fin 5,
      MvPolynomial.homogeneousComponent d (S.q k) = r k • MvPolynomial.homogeneousComponent d (S.q i_top) :=
    fun d hd k => by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hw_mem_span k)
      have hc' : Pi.single k (1 : F) - r k • Pi.single i_top (1 : F) = ∑ j : Fin 4, c j • v j := by
        rw [← hc, Finsupp.sum_fintype c (fun j a => a • v j) (fun _ => zero_smul F _)]
      have hev_single : ∀ i : Fin 5,
          ∑ m : Fin 5, ((Pi.single i (1 : F) : Fin 5 → F) m) • MvPolynomial.homogeneousComponent d (S.q m) =
            MvPolynomial.homogeneousComponent d (S.q i) := fun i => by
        rw [Finset.sum_eq_single i (fun m _ hm => by simp [Pi.single_eq_of_ne hm])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp
      have hsub0 : MvPolynomial.homogeneousComponent d (S.q k) -
          r k • MvPolynomial.homogeneousComponent d (S.q i_top) = 0 := by
        calc MvPolynomial.homogeneousComponent d (S.q k) -
              r k • MvPolynomial.homogeneousComponent d (S.q i_top)
            = ∑ m : Fin 5, ((Pi.single k (1 : F) - r k • Pi.single i_top (1 : F) : Fin 5 → F) m) •
                MvPolynomial.homogeneousComponent d (S.q m) := by
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib]
                simp_rw [← smul_smul]
                rw [← Finset.smul_sum, hev_single k, hev_single i_top]
          _ = ∑ m : Fin 5, (∑ j : Fin 4, c j • v j) m •
                MvPolynomial.homogeneousComponent d (S.q m) :=
                Finset.sum_congr rfl fun m _ => by rw [congrFun hc' m]
          _ = ∑ j : Fin 4, c j • ∑ m : Fin 5, v j m • MvPolynomial.homogeneousComponent d (S.q m) := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun m _ => by rw [smul_smul]
          _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hQ_zero d hd j, smul_zero]
      exact sub_eq_zero.mp hsub0
  exact ⟨r, hr_top, hr_eq, hr_zero, hvr, hw_mem_span, hQd_all⟩

private lemma orbit3a_five_W_facts {F : Type*} [Field F] {D : ℕ} (hD3 : 3 ≤ D)
    (S : CircuitSeq F (Fin 7) 5)
    (hnonred : ∀ i : Fin 5, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x}))
    (hq_ne : ∀ i : Fin 5, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree)
    (hu_ne : ∀ i : Fin 5, ∀ u ∈ S.factors i, u ≠ 0)
    (i_top : Fin 5) (hD_eq : (S.q i_top).totalDegree = D) (hD_le : ∀ i : Fin 5, (S.q i).totalDegree ≤ D)
    (aff : Fin 4 → MvPolynomial (Fin 7) F) (v : Fin 4 → Fin 5 → F)
    (haff_deg : ∀ j, (aff j).totalDegree ≤ 1)
    (hv_eq : ∀ j, orbit3aCoordFun F j = aff j + ∑ i : Fin 5, v j i • S.q i)
    (hQD_ne : MvPolynomial.homogeneousComponent D (S.q i_top) ≠ 0)
    (r : Fin 5 → F) (hr_top : r i_top = 1)
    (hr_eq : ∀ k : Fin 5, MvPolynomial.homogeneousComponent D (S.q k) =
      r k • MvPolynomial.homogeneousComponent D (S.q i_top))
    (hr_zero : ∀ k : Fin 5, r k = 0 → ∃ d : Fin 4 → F, Pi.single k 1 = ∑ j : Fin 4, d j • v j)
    (hvr : ∀ j : Fin 4, ∑ k : Fin 5, v j k * r k = 0)
    (hw_mem_span : ∀ k : Fin 5, Pi.single k 1 - r k • Pi.single i_top (1 : F) ∈ Submodule.span F (Set.range v))
    (hQd_all : ∀ d, 3 ≤ d → ∀ k : Fin 5, MvPolynomial.homogeneousComponent d (S.q k) =
      r k • MvPolynomial.homogeneousComponent d (S.q i_top)) :
    (∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (((r k₁)⁻¹ • S.q k₁) - ((r k₂)⁻¹ • S.q k₂)).totalDegree ≤ 2) ∧
    (∀ k, r k ≠ 0 → (S.q k).totalDegree = D) ∧
    (∀ k, r k ≠ 0 → MvPolynomial.homogeneousComponent D ((r k)⁻¹ • S.q k) =
      MvPolynomial.homogeneousComponent D (S.q i_top)) ∧
    (∀ j : Fin 4, ∃ γ : F, orbit3aCoordFun F j - γ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F { x | ∃ k : Fin 5, r k ≠ 0 ∧
        x = MvPolynomial.homogeneousComponent 2 ((r k)⁻¹ • S.q k - (r i_top)⁻¹ • S.q i_top) }) ∧
    (r 0 ≠ 0 ∨ r 1 ≠ 0) ∧
    (∀ k, r k ≠ 0 → ∀ u ∈ S.factors k, u.totalDegree ≤ 2 ∧
      MvPolynomial.homogeneousComponent 2 u ∈ Submodule.span F (Set.range (orbit3aCoordFun F)) ∧
      ((∀ k' : Fin 5, r k' ≠ 0) → (k = 0 ∨ k = 1) → u.totalDegree ≤ 1) ∧
      ((∀ j : Fin 5, j < k → r j = 0) → u.totalDegree = 2 → ∃ α : F, α ≠ 0 ∧
        MvPolynomial.homogeneousComponent 2 u = α • (MvPolynomial.X 0 * MvPolynomial.X 1))) := by
  classical
  let Φ2 : (Fin 5 → F) →ₗ[F] MvPolynomial (Fin 7) F :=
    { toFun := fun w => ∑ k : Fin 5, w k • MvPolynomial.homogeneousComponent 2 (S.q k)
      map_add' := fun w₁ w₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
        RingHom.id_apply] }
  have heval_single : ∀ (f : Fin 5 → MvPolynomial (Fin 7) F) (i : Fin 5),
      (∑ m : Fin 5, ((Pi.single i (1 : F) : Fin 5 → F) m) • f m) = f i := fun f i => by
    rw [Finset.sum_eq_single i (fun m _ hm => by simp [Pi.single_eq_of_ne hm])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  let P : Fin 5 → MvPolynomial (Fin 7) F := fun k => (r k)⁻¹ • S.q k
  have hP_diff : ∀ k₁ k₂, r k₁ ≠ 0 → r k₂ ≠ 0 → (P k₁ - P k₂).totalDegree ≤ 2 := fun k₁ k₂ hr1 hr2 =>
    totalDegree_le_two_of_homogeneousComponent_eq_zero fun d hd => by
      rw [map_sub]
      dsimp only [P]
      rw [map_smul, map_smul, hQd_all d hd k₁, hQd_all d hd k₂, smul_smul, smul_smul,
        inv_mul_cancel₀ hr1, inv_mul_cancel₀ hr2, sub_self]
  have hq_degD : ∀ k, r k ≠ 0 → (S.q k).totalDegree = D := fun k hrk =>
    le_antisymm (hD_le k) (by
      by_contra hlt
      have hz := MvPolynomial.homogeneousComponent_eq_zero D (S.q k) (by omega)
      rw [hr_eq k] at hz
      exact hQD_ne ((smul_eq_zero.mp hz).resolve_left hrk))
  have hPk_top : ∀ k, r k ≠ 0 → MvPolynomial.homogeneousComponent D (P k) =
      MvPolynomial.homogeneousComponent D (S.q i_top) := fun k hrk => by
    dsimp only [P]
    rw [map_smul, hr_eq k, smul_smul, inv_mul_cancel₀ hrk, one_smul]
  have hΦ2_v : ∀ j : Fin 4, Φ2 (v j) = orbit3aCoordFun F j := fun j => by
    change ∑ i : Fin 5, v j i • MvPolynomial.homogeneousComponent 2 (S.q i) = _
    have hcongr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) 2) (hv_eq j)
    rw [MvPolynomial.homogeneousComponent_eq_self (orbit3aCoordFun_isHomogeneous_two F j),
      map_add, MvPolynomial.homogeneousComponent_eq_zero 2 (aff j) (by have := haff_deg j; omega),
      zero_add, map_sum] at hcongr
    simp_rw [map_smul] at hcongr
    exact hcongr.symm
  have hP_in_coord : ∀ k, r k ≠ 0 →
      MvPolynomial.homogeneousComponent 2 (P k - P i_top) ∈
        Submodule.span F (Set.range (orbit3aCoordFun F)) := fun k hrk => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hw_mem_span k)
    have hΦ2_w : Φ2 (Pi.single k (1 : F) - r k • Pi.single i_top (1 : F)) =
        r k • MvPolynomial.homogeneousComponent 2 (P k - P i_top) := by
      rw [map_sub, map_smul]
      change (∑ m : Fin 5, ((Pi.single k (1 : F) : Fin 5 → F) m) • MvPolynomial.homogeneousComponent 2 (S.q m)) -
          r k • (∑ m : Fin 5, ((Pi.single i_top (1 : F) : Fin 5 → F) m) • MvPolynomial.homogeneousComponent 2 (S.q m)) = _
      rw [heval_single _ k, heval_single _ i_top]
      dsimp only [P]
      rw [map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul,
        mul_inv_cancel₀ hrk, hr_top, inv_one, mul_one, one_smul]
    have hmem_span : Φ2 (Pi.single k (1 : F) - r k • Pi.single i_top (1 : F)) ∈
        Submodule.span F (Set.range (orbit3aCoordFun F)) := by
      rw [← hc, Finsupp.sum_fintype c (fun i a => a • v i) (fun _ => zero_smul F _), map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, hΦ2_v j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hΦ2_w] at hmem_span
    have := Submodule.smul_mem _ (r k)⁻¹ hmem_span
    rwa [smul_smul, inv_mul_cancel₀ hrk, one_smul] at this
  have hr0_xy : ∀ k : Fin 5, r k = 0 →
      (S.q k).totalDegree ≤ 2 ∧
      ∃ β : F, β ≠ 0 ∧ MvPolynomial.homogeneousComponent 2 (S.q k) = β • (MvPolynomial.X 0 * MvPolynomial.X 1) :=
    fun k hk0 => by
      have hk2 : (S.q k).totalDegree ≤ 2 :=
        totalDegree_le_two_of_homogeneousComponent_eq_zero fun d hd => by
          rw [hQd_all d hd k, hk0, zero_smul]
      obtain ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, hfac⟩ := deg_two_gate_factor_hom2 S hnonred hq_ne hu_ne k hk2
      obtain ⟨d, hd⟩ := hr_zero k hk0
      have hhom2_eq : MvPolynomial.homogeneousComponent 2 (S.q k) = ∑ j : Fin 4, d j • orbit3aCoordFun F j := by
        have hlin : ∑ i : Fin 5, ((Pi.single k (1 : F) : Fin 5 → F) i) •
            MvPolynomial.homogeneousComponent 2 (S.q i) =
            ∑ j : Fin 4, d j • orbit3aCoordFun F j := by
          calc ∑ i : Fin 5, ((Pi.single k (1 : F) : Fin 5 → F) i) •
                MvPolynomial.homogeneousComponent 2 (S.q i)
              = ∑ i : Fin 5, (∑ j : Fin 4, d j • v j) i •
                  MvPolynomial.homogeneousComponent 2 (S.q i) :=
                  Finset.sum_congr rfl fun i _ => by rw [congrFun hd i]
            _ = ∑ i : Fin 5, ∑ j : Fin 4, (d j * v j i) • MvPolynomial.homogeneousComponent 2 (S.q i) :=
                  Finset.sum_congr rfl fun i _ => by
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
            _ = ∑ j : Fin 4, d j • Φ2 (v j) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  change _ = d j • ∑ i : Fin 5, v j i • MvPolynomial.homogeneousComponent 2 (S.q i)
                  rw [Finset.smul_sum]
                  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
            _ = ∑ j : Fin 4, d j • orbit3aCoordFun F j :=
                  Finset.sum_congr rfl fun j _ => by rw [hΦ2_v j]
        rw [heval_single _ k] at hlin
        exact hlin
      have huniq := orbit3aCoord_unique_rank2_line d ℓ₁ ℓ₂ hℓ₁ hℓ₂ (hhom2_eq.symm.trans hfac)
      have hsum_xy : MvPolynomial.homogeneousComponent 2 (S.q k) = d 1 • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        rw [hhom2_eq, Fin.sum_univ_four, huniq.1, huniq.2.1, huniq.2.2]
        simp [orbit3aCoordFun]
      have hd1_ne : d 1 ≠ 0 := fun hd0 => by
        rw [hd0, zero_smul] at hsum_xy
        have hq_d2 : (S.q k).totalDegree = 2 := le_antisymm hk2 (hq_ne k).2
        have := homogeneousComponent_top_ne_zero (hq_ne k).1
        rw [hq_d2, hsum_xy] at this
        exact this rfl
      exact ⟨hk2, d 1, hd1_ne, hsum_xy⟩
  let W_set : Set (MvPolynomial (Fin 7) F) :=
    { x | ∃ k : Fin 5, r k ≠ 0 ∧ x = MvPolynomial.homogeneousComponent 2 (P k - P i_top) }
  have hcoord_span : ∀ j : Fin 4, ∃ γ : F, orbit3aCoordFun F j - γ • (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      Submodule.span F W_set := by
    intro j
    have hβ_ex : ∀ k : Fin 5, ∃ β : F, r k = 0 →
        MvPolynomial.homogeneousComponent 2 (S.q k) = β • (MvPolynomial.X 0 * MvPolynomial.X 1) := fun k => by
      by_cases hk0 : r k = 0
      · obtain ⟨_, β, _, hβ⟩ := hr0_xy k hk0; exact ⟨β, fun _ => hβ⟩
      · exact ⟨0, fun h => absurd h hk0⟩
    choose β_fn hβ_fn using hβ_ex
    refine ⟨∑ k : Fin 5, if r k = 0 then v j k * β_fn k else 0, ?_⟩
    have hsplit : orbit3aCoordFun F j =
        (∑ k : Fin 5, if r k = 0 then (v j k * β_fn k) • (MvPolynomial.X 0 * MvPolynomial.X 1)
          else (v j k * r k) • MvPolynomial.homogeneousComponent 2 (P k - P i_top)) := by
      rw [← hΦ2_v j]
      change ∑ k : Fin 5, v j k • MvPolynomial.homogeneousComponent 2 (S.q k) = _
      have hzero_P : (∑ k : Fin 5, v j k * r k) • MvPolynomial.homogeneousComponent 2 (P i_top) = 0 := by
        rw [hvr j, zero_smul]
      rw [← sub_zero (∑ k : Fin 5, v j k • MvPolynomial.homogeneousComponent 2 (S.q k)), ← hzero_P,
        Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk0 : r k = 0
      · simp only [hk0, ↓reduceIte, mul_zero, zero_smul, sub_zero]
        rw [hβ_fn k hk0, smul_smul]
      · simp only [hk0, ↓reduceIte]
        rw [map_sub, map_smul]
        dsimp only [P]
        rw [map_smul, smul_sub, smul_smul, smul_smul, mul_assoc (v j k) (r k) (r k)⁻¹,
          mul_inv_cancel₀ hk0, mul_one]
    have hsub_eq : orbit3aCoordFun F j -
        (∑ k : Fin 5, if r k = 0 then v j k * β_fn k else 0) • (MvPolynomial.X 0 * MvPolynomial.X 1) =
        ∑ k : Fin 5, if r k = 0 then 0 else (v j k * r k) • MvPolynomial.homogeneousComponent 2 (P k - P i_top) := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk0 : r k = 0 <;> simp [hk0]
    rw [hsub_eq]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk0 : r k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk0, rfl⟩)
  have hnonzero_ge4 : 4 ≤ (Finset.univ.filter fun k : Fin 5 => r k ≠ 0).card := by
    by_contra hlt4
    let S_ne : Finset (Fin 5) := Finset.univ.filter fun k : Fin 5 => r k ≠ 0 ∧ k ≠ i_top
    have hS_card : S_ne.card ≤ 2 := by
      have hsub : S_ne ⊆ (Finset.univ.filter fun k : Fin 5 => r k ≠ 0).erase i_top := fun k hk => by
        simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_erase.mpr ⟨hk.2, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.1⟩⟩
      have hin : i_top ∈ Finset.univ.filter (fun k : Fin 5 => r k ≠ 0) := by
        simp [hr_top]
      have := Finset.card_erase_of_mem hin
      have hcard_lt : (Finset.univ.filter fun k : Fin 5 => r k ≠ 0).card ≤ 3 := by omega
      exact le_trans (Finset.card_le_card hsub) (by omega)
    let s_set : Finset (MvPolynomial (Fin 7) F) :=
      S_ne.image fun k => MvPolynomial.homogeneousComponent 2 (P k - P i_top)
    have hW_le : Submodule.span F W_set ≤ Submodule.span F (s_set : Set (MvPolynomial (Fin 7) F)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hrk, rfl⟩
      by_cases hki : k = i_top
      · subst hki; simp
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hrk, hki⟩, rfl⟩))
    have : Module.Finite F (Submodule.span F (s_set : Set (MvPolynomial (Fin 7) F))) :=
      Module.Finite.span_of_finite F s_set.finite_toSet
    have hdim_W : Module.finrank F (Submodule.span F (s_set : Set (MvPolynomial (Fin 7) F))) ≤ 2 :=
      (finrank_span_finset_le_card s_set).trans (le_trans Finset.card_image_le hS_card)
    obtain ⟨γ0, hγ0⟩ := hcoord_span 0
    obtain ⟨γ2, hγ2⟩ := hcoord_span 2
    obtain ⟨γ3, hγ3⟩ := hcoord_span 3
    let f3 : Fin 3 → MvPolynomial (Fin 7) F := fun i => match i with
      | 0 => orbit3aCoordFun F 0 - γ0 • (MvPolynomial.X 0 * MvPolynomial.X 1)
      | 1 => orbit3aCoordFun F 2 - γ2 • (MvPolynomial.X 0 * MvPolynomial.X 1)
      | 2 => orbit3aCoordFun F 3 - γ3 • (MvPolynomial.X 0 * MvPolynomial.X 1)
    have hf3_li : LinearIndependent F f3 := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      let c4 : Fin 4 → F := fun j => match j with
        | 0 => a 0
        | 1 => -(a 0 * γ0 + a 1 * γ2 + a 2 * γ3)
        | 2 => a 1
        | 3 => a 2
      have hc4 : ∑ j : Fin 4, c4 j • orbit3aCoordFun F j = 0 := by
        rw [Fin.sum_univ_four]
        have ha' : a 0 • f3 0 + a 1 • f3 1 + a 2 • f3 2 = 0 := by
          simpa [Fin.sum_univ_three] using ha
        have hxy : orbit3aCoordFun F 1 = MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [orbit3aCoordFun]
        rw [← ha']
        simp only [f3, c4, hxy, smul_sub, smul_smul, neg_smul]
        module
      have hc0 := Fintype.linearIndependent_iff.mp (orbit3aCoord_linearIndependent) c4 hc4
      intro i; fin_cases i
      · exact hc0 0
      · exact hc0 2
      · exact hc0 3
    have hf3_le : Submodule.span F (Set.range f3) ≤ Submodule.span F (s_set : Set (MvPolynomial (Fin 7) F)) := by
      refine le_trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)) hW_le
      fin_cases i <;> [exact hγ0; exact hγ2; exact hγ3]
    have hdim3 : 3 ≤ Module.finrank F (Submodule.span F (s_set : Set (MvPolynomial (Fin 7) F))) := by
      have h3 := finrank_span_eq_card hf3_li
      rw [Fintype.card_fin] at h3
      exact h3 ▸ Submodule.finrank_mono hf3_le
    omega
  have h01 : r 0 ≠ 0 ∨ r 1 ≠ 0 := by
    by_contra h01'
    push Not at h01'
    have hsub : (Finset.univ.filter fun k : Fin 5 => r k ≠ 0) ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      fin_cases k <;> simp [h01'.1, h01'.2] at hk ⊢
    have := Finset.card_le_card hsub
    have hcard3 : ({2, 3, 4} : Finset (Fin 5)).card ≤ 3 := by decide
    omega
  have hW_in_coord : Submodule.span F W_set ≤ Submodule.span F (Set.range (orbit3aCoordFun F)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hrk, rfl⟩
    exact hP_in_coord k hrk
  refine ⟨hP_diff, hq_degD, hPk_top, hcoord_span, h01, fun k hrk u hu => ?_⟩
  have hfac_mem := S.factors_mem k u hu
  rw [Submodule.span_union, Submodule.mem_sup] at hfac_mem
  obtain ⟨aff_u, haff_u, qp_u, hqp_u, hsum_u⟩ := hfac_mem
  have haff_deg1 : aff_u.totalDegree ≤ 1 := totalDegree_le_one_of_mem_span_affine_const
    (by rintro g (⟨c, rfl⟩ | ⟨i, rfl⟩) <;> simp) haff_u
  obtain ⟨b_u, hb_zero, hqp_eq⟩ := qpart_fin5_repr S k hqp_u
  let β_H : F := ∑ j : Fin 5, if r j = 0 then 0 else b_u j * r j
  have hu_decomp : u = aff_u + β_H • P i_top +
      (∑ j : Fin 5, if r j = 0 then b_u j • S.q j else (b_u j * r j) • (P j - P i_top)) := by
    rw [← hsum_u, hqp_eq]
    dsimp only [β_H]
    rw [Finset.sum_smul, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj0 : r j = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      rw [smul_sub]
      dsimp only [P]
      rw [hr_top, inv_one, one_smul, smul_smul, mul_assoc (b_u j) (r j) (r j)⁻¹, mul_inv_cancel₀ hj0, mul_one]
      abel
  have htail_deg2 : (aff_u + ∑ j : Fin 5, if r j = 0 then b_u j • S.q j
      else (b_u j * r j) • (P j - P i_top)).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    by_cases hj0 : r j = 0
    · simp only [hj0, ↓reduceIte]
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (hr0_xy j hj0).1
    · simp only [hj0, ↓reduceIte]
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (hP_diff j i_top hj0 (by simp [hr_top]))
  have hβH0 : β_H = 0 := by
    by_contra hne
    have hu_deg_lt : u.totalDegree < D := by
      rw [← hq_degD k hrk]
      exact nonred_factor_totalDegree_lt S hnonred k (hq_ne k).1 (hu_ne k) hu
    have hPD : (P i_top).totalDegree = D := by
      simp only [P, hr_top, inv_one, one_smul, hD_eq]
    have hhomD_u : MvPolynomial.homogeneousComponent D u = β_H • MvPolynomial.homogeneousComponent D (P i_top) := by
      have h0_tail : MvPolynomial.homogeneousComponent D (aff_u + ∑ j : Fin 5,
          if r j = 0 then b_u j • S.q j else (b_u j * r j) • (P j - P i_top)) = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero D _ (by omega)
      have hrew : u = β_H • P i_top + (aff_u + ∑ j : Fin 5,
          if r j = 0 then b_u j • S.q j else (b_u j * r j) • (P j - P i_top)) := by
        rw [hu_decomp]; abel
      rw [hrew, map_add, h0_tail, add_zero, map_smul]
    have hhomD_ne : MvPolynomial.homogeneousComponent D u ≠ 0 := by
      rw [hhomD_u, hPk_top i_top (by simp [hr_top])]
      exact smul_ne_zero hne hQD_ne
    have hz := MvPolynomial.homogeneousComponent_eq_zero D u hu_deg_lt
    exact hhomD_ne hz
  rw [hβH0, zero_smul, add_zero] at hu_decomp
  have hu2 : u.totalDegree ≤ 2 := by rw [hu_decomp]; exact htail_deg2
  have hhom2_u_mem : MvPolynomial.homogeneousComponent 2 u ∈ Submodule.span F (Set.range (orbit3aCoordFun F)) := by
    rw [hu_decomp, map_add, MvPolynomial.homogeneousComponent_eq_zero 2 aff_u (by omega), zero_add, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj0 : r j = 0
    · simp only [hj0, ↓reduceIte, map_smul]
      obtain ⟨_, β, _, hβ⟩ := hr0_xy j hj0
      rw [hβ]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp [orbit3aCoordFun]⟩))
    · simp only [hj0, ↓reduceIte, map_smul]
      exact Submodule.smul_mem _ _ (hW_in_coord (Submodule.subset_span ⟨j, hj0, rfl⟩))
  refine ⟨hu2, hhom2_u_mem, fun hall hk01 => ?_, fun hlt_zero hu_eq2 => ?_⟩
  · have hb_all0 : ∀ j : Fin 5, b_u j = 0 := fun j => by
      rcases hk01 with rfl | rfl
      · exact hb_zero j (Fin.not_lt_zero j)
      · by_cases hj0 : j = 0
        · subst hj0
          have hβ0' : b_u 0 * r 0 = 0 := by
            have hsum0 : β_H = b_u 0 * r 0 := by
              dsimp only [β_H]
              rw [Finset.sum_eq_single (0 : Fin 5)]
              · simp [hall 0]
              · intro m _ hm
                have hmlt : ¬ m < (1 : Fin 5) := fun hlt => hm (Fin.ext (by simp at hlt; omega))
                simp [hb_zero m hmlt]
              · intro h0; exact absurd (Finset.mem_univ 0) h0
            rw [← hsum0, hβH0]
          exact (mul_eq_zero.mp hβ0').resolve_right (hall 0)
        · exact hb_zero j fun hlt => hj0 (Fin.ext (by simp at hlt; omega))
    have hu_eq_aff : u = aff_u := by
      rw [← hsum_u, hqp_eq]
      simp [hb_all0]
    rw [hu_eq_aff]
    exact haff_deg1
  · have hβ_ex : ∀ j : Fin 5, ∃ β : F, r j = 0 →
        MvPolynomial.homogeneousComponent 2 (S.q j) = β • (MvPolynomial.X 0 * MvPolynomial.X 1) := fun j => by
      by_cases hj0 : r j = 0
      · obtain ⟨_, β, _, hβ⟩ := hr0_xy j hj0; exact ⟨β, fun _ => hβ⟩
      · exact ⟨0, fun h => absurd h hj0⟩
    choose β_j hβ_j using hβ_ex
    have hhom2_eq : MvPolynomial.homogeneousComponent 2 u =
        (∑ j : Fin 5, if r j = 0 then b_u j * β_j j else 0) • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      rw [hu_decomp, map_add, MvPolynomial.homogeneousComponent_eq_zero 2 aff_u (by omega), zero_add, map_sum,
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj0 : r j = 0
      · simp only [hj0, ↓reduceIte, map_smul, hβ_j j hj0, smul_smul]
      · have hj_nlt : ¬ j < k := fun hlt => hj0 (hlt_zero j hlt)
        simp [hj0, hb_zero j hj_nlt]
    have hne_s : (∑ j : Fin 5, if r j = 0 then b_u j * β_j j else 0) ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hhom2_eq
      have := homogeneousComponent_top_ne_zero (hu_ne k u hu)
      rw [hu_eq2, hhom2_eq] at this
      exact this rfl
    exact ⟨_, hne_s, hhom2_eq⟩

private lemma orbit3a_five_contradiction {F : Type*} [Field F]
    (S : CircuitSeq F (Fin 7) 5) (hcomp : S.computes (List.ofFn (orbit3aCoordFun F)))
    (hnonred : ∀ i : Fin 5, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x})) :
    False := by
  classical
  by_cases hdeg2 : ∀ i : Fin 5, (S.q i).totalDegree ≤ 2
  · exact orbit3a_subcase_deg_le_two (by omega) S hcomp hnonred hdeg2
  · push Not at hdeg2
    obtain ⟨i₀, hi₀⟩ := hdeg2
    let D : ℕ := Finset.univ.sup fun i : Fin 5 => (S.q i).totalDegree
    obtain ⟨i_top, _, hi_top⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 5))
      ⟨i₀, Finset.mem_univ i₀⟩ fun i => (S.q i).totalDegree
    have hD_eq : (S.q i_top).totalDegree = D := hi_top.symm
    have hD_le : ∀ i : Fin 5, (S.q i).totalDegree ≤ D := fun i =>
      Finset.le_sup (f := fun j : Fin 5 => (S.q j).totalDegree) (Finset.mem_univ i)
    have hD3 : 3 ≤ D := by have := hD_le i₀; omega
    obtain ⟨hq_ne, hu_ne⟩ := orbit3a_coord_gate_nonred_bounds S hnonred
    obtain ⟨aff, v, haff_deg, hv_eq, hv_li⟩ := orbit3a_coord_linearIndependent_v S hcomp
    have hQD_ne : MvPolynomial.homogeneousComponent D (S.q i_top) ≠ 0 := by
      rw [← hD_eq]; exact homogeneousComponent_top_ne_zero (hq_ne i_top).1
    obtain ⟨r, hr_top, hr_eq, hr_zero, hvr, hw_mem_span, hQd_all⟩ :=
      orbit3a_five_rank4_setup hD3 S hq_ne i_top hD_eq aff v haff_deg hv_eq hv_li
    obtain ⟨hP_diff, hq_degD, hPk_top, hcoord_span, h01, hfac_info⟩ :=
      orbit3a_five_W_facts hD3 S hnonred hq_ne hu_ne i_top hD_eq hD_le aff v haff_deg hv_eq
        hQD_ne r hr_top hr_eq hr_zero hvr hw_mem_span hQd_all
    let P : Fin 5 → MvPolynomial (Fin 7) F := fun k => (r k)⁻¹ • S.q k
    have hP_def : ∀ k, r k ≠ 0 → P k = (r k)⁻¹ • S.q k := fun _ _ => rfl
    obtain ⟨α₂, hα₂⟩ := hcoord_span 2
    let k_base : Fin 5 := if r 0 ≠ 0 then 0 else 1
    have hr_base : r k_base ≠ 0 := by
      dsimp only [k_base]
      split_ifs with h0
      · exact h0
      · exact h01.resolve_left h0
    have hk_base_lt0 : ∀ j : Fin 5, j < k_base → r j = 0 := fun j hj => by
      dsimp only [k_base] at hj
      split_ifs at hj with h0
      · exact absurd hj (Fin.not_lt_zero j)
      · have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0; push Not at h0; exact h0
    obtain ⟨c_top, M₀, hc_top, hM₀, hM₀_len, hM₀_prod⟩ := factor_hom_deg2_list (S.factors k_base) (hu_ne k_base)
      (fun u hu => (hfac_info k_base hr_base u hu).1)
      (fun u hu hu2 => (hfac_info k_base hr_base u hu).2.2.2 hk_base_lt0 hu2)
    rw [← S.q_eq k_base, hq_degD k_base hr_base] at hM₀_len hM₀_prod
    let c_base : F := (r k_base)⁻¹ * c_top
    have hc_base : c_base ≠ 0 := mul_ne_zero (inv_ne_zero hr_base) hc_top
    have hQD_eq : ∀ k, r k ≠ 0 → MvPolynomial.homogeneousComponent D (S.q k) =
        MvPolynomial.C (r k * c_base) * M₀.prod := fun k hrk => by
      have h1 : MvPolynomial.homogeneousComponent D (S.q i_top) = MvPolynomial.C c_base * M₀.prod := by
        have hkb := hr_eq k_base
        rw [hM₀_prod] at hkb
        have := congrArg (fun p : MvPolynomial (Fin 7) F => (r k_base)⁻¹ • p) hkb
        rw [smul_smul, inv_mul_cancel₀ hr_base, one_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
          ← mul_assoc, ← map_mul] at this
        exact this.symm
      rw [hr_eq k, h1, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    have hM₀_prime : ∀ ℓ ∈ M₀, Prime ℓ := fun ℓ hℓ =>
      mvPolynomial_prime_of_totalDegree_one ((hM₀ ℓ hℓ).1.totalDegree (hM₀ ℓ hℓ).2)
    have hfac_dvd : ∀ k, r k ≠ 0 → ∀ u ∈ S.factors k, u.totalDegree = 1 →
        ∃ ℓ ∈ M₀, Associated (MvPolynomial.homogeneousComponent 1 u) ℓ := fun k hrk u hu hu1 => by
      have hperm := List.perm_cons_erase hu
      let w := ((S.factors k).erase u).prod
      have hqk_mul : S.q k = u * w := by rw [S.q_eq k, hperm.prod_eq, List.prod_cons]
      have hw_ne : w ≠ 0 := fun hw0 => (hq_ne k).1 (by rw [hqk_mul, hw0, mul_zero])
      have hw_deg : u.totalDegree + w.totalDegree = D := by
        rw [← totalDegree_mul_eq (hu_ne k u hu) hw_ne, ← hqk_mul, hq_degD k hrk]
      have htop_k := homogeneousComponent_top_mul u w
      rw [← hqk_mul, hw_deg, hu1] at htop_k
      have hu1_ne : MvPolynomial.homogeneousComponent 1 u ≠ 0 := by
        have := homogeneousComponent_top_ne_zero (hu_ne k u hu); rwa [hu1] at this
      have hu1_prime : Prime (MvPolynomial.homogeneousComponent 1 u) :=
        mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.homogeneousComponent_isHomogeneous 1 u).totalDegree hu1_ne)
      have hu1_dvd : MvPolynomial.homogeneousComponent 1 u ∣ M₀.prod := by
        have hcinv : (MvPolynomial.C (r k * c_base)⁻¹ : MvPolynomial (Fin 7) F) * MvPolynomial.C (r k * c_base) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero hrk hc_base), map_one]
        refine ⟨MvPolynomial.C (r k * c_base)⁻¹ * MvPolynomial.homogeneousComponent w.totalDegree w, ?_⟩
        calc M₀.prod = 1 * M₀.prod := (one_mul _).symm
          _ = MvPolynomial.C (r k * c_base)⁻¹ * (MvPolynomial.C (r k * c_base) * M₀.prod) := by rw [← hcinv, mul_assoc]
          _ = MvPolynomial.homogeneousComponent 1 u * (MvPolynomial.C (r k * c_base)⁻¹ *
                MvPolynomial.homogeneousComponent w.totalDegree w) := by
              rw [← hQD_eq k hrk, htop_k, mul_left_comm]
      obtain ⟨ℓ, hℓM₀, hdvd_ℓ⟩ := prime_dvd_list_prod hu1_prime hu1_dvd
      exact ⟨ℓ, hℓM₀, hu1_prime.associated_of_dvd (hM₀_prime ℓ hℓM₀) hdvd_ℓ⟩
    have hfac_xy : ∀ k, r k ≠ 0 → ∀ u ∈ S.factors k, u.totalDegree = 2 →
        ∃ α : F, α ≠ 0 ∧ MvPolynomial.homogeneousComponent 2 u = α • (MvPolynomial.X 0 * MvPolynomial.X 1) :=
      fun k hrk u hu hu2 => by
        have hperm := List.perm_cons_erase hu
        let w := ((S.factors k).erase u).prod
        have hqk_mul : S.q k = u * w := by rw [S.q_eq k, hperm.prod_eq, List.prod_cons]
        have hw_ne : w ≠ 0 := fun hw0 => (hq_ne k).1 (by rw [hqk_mul, hw0, mul_zero])
        have hw_deg : u.totalDegree + w.totalDegree = D := by
          rw [← totalDegree_mul_eq (hu_ne k u hu) hw_ne, ← hqk_mul, hq_degD k hrk]
        have htop_k := homogeneousComponent_top_mul u w
        rw [← hqk_mul, hw_deg, hu2] at htop_k
        have hu2_ne : MvPolynomial.homogeneousComponent 2 u ≠ 0 := by
          have := homogeneousComponent_top_ne_zero (hu_ne k u hu); rwa [hu2] at this
        have hu2_deg : (MvPolynomial.homogeneousComponent 2 u).totalDegree = 2 :=
          (MvPolynomial.homogeneousComponent_isHomogeneous 2 u).totalDegree hu2_ne
        have hu2_dvd : MvPolynomial.homogeneousComponent 2 u ∣ M₀.prod := by
          have hcinv : (MvPolynomial.C (r k * c_base)⁻¹ : MvPolynomial (Fin 7) F) * MvPolynomial.C (r k * c_base) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero hrk hc_base), map_one]
          refine ⟨MvPolynomial.C (r k * c_base)⁻¹ * MvPolynomial.homogeneousComponent w.totalDegree w, ?_⟩
          calc M₀.prod = 1 * M₀.prod := (one_mul _).symm
            _ = MvPolynomial.C (r k * c_base)⁻¹ * (MvPolynomial.C (r k * c_base) * M₀.prod) := by rw [← hcinv, mul_assoc]
            _ = MvPolynomial.homogeneousComponent 2 u * (MvPolynomial.C (r k * c_base)⁻¹ *
                  MvPolynomial.homogeneousComponent w.totalDegree w) := by
                rw [← hQD_eq k hrk, htop_k, mul_left_comm]
        obtain ⟨c', ℓ₁, ℓ₂, hℓ₁, hℓ₂, hfac⟩ := dvd_prime_list_of_totalDegree_two
          (MvPolynomial.homogeneousComponent_isHomogeneous 2 u) hu2_deg hM₀ hu2_dvd
        obtain ⟨c4, hc4⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hfac_info k hrk u hu).2.1
        have hsum_u2 : ∑ j : Fin 4, c4 j • orbit3aCoordFun F j = MvPolynomial.homogeneousComponent 2 u := by
          rw [← hc4, Finsupp.sum_fintype]; intro; simp
        have huniq := orbit3aCoord_unique_rank2_line c4 (c' • ℓ₁) ℓ₂ (isHomogeneous_smul c' hℓ₁) hℓ₂
          (hsum_u2.trans hfac)
        have heq_xy : MvPolynomial.homogeneousComponent 2 u = c4 1 • (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          rw [← hsum_u2, Fin.sum_univ_four, huniq.1, huniq.2.1, huniq.2.2]
          simp [orbit3aCoordFun]
        have hc1_ne : c4 1 ≠ 0 := fun h0 => hu2_ne (by rw [heq_xy, h0, zero_smul])
        exact ⟨c4 1, hc1_ne, heq_xy⟩
    by_cases hfac1_all : ∀ k, r k ≠ 0 → ∀ u ∈ S.factors k, u.totalDegree ≤ 1
    · exact xy_not_dvd_contradiction S D hD3 hq_ne hu_ne r i_top hr_top P hP_def hq_degD hPk_top hP_diff
        ⟨α₂, hα₂⟩ M₀ hM₀ hc_base hQD_eq hfac1_all
    · push Not at hfac1_all
      obtain ⟨k₂, hrk₂, u₂, hu₂_mem, hu₂_gt1⟩ := hfac1_all
      have hu₂_eq2 : u₂.totalDegree = 2 := by
        have := (hfac_info k₂ hrk₂ u₂ hu₂_mem).1; omega
      obtain ⟨α₂', hα₂'_ne, hα₂'_eq⟩ := hfac_xy k₂ hrk₂ u₂ hu₂_mem hu₂_eq2
      obtain ⟨c_s, vx, vy, M_other, hc_s, hD_sum', hMo, hMo_rev, hM₀_split⟩ :=
        split_deg1_list_by_X0_X1 M₀ hM₀
      let c_base_full : F := c_base * c_s
      have hc_bf : c_base_full ≠ 0 := mul_ne_zero hc_base hc_s
      have hQD_split : ∀ k, r k ≠ 0 → MvPolynomial.homogeneousComponent D (S.q k) =
          MvPolynomial.C (r k * c_base_full) * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy * M_other.prod :=
        fun k hrk => by
          rw [hQD_eq k hrk, hM₀_split]
          dsimp only [c_base_full]
          simp only [map_mul]
          ring
      have hxy_dvd_k2 : MvPolynomial.X 0 * MvPolynomial.X 1 ∣
          MvPolynomial.C (r k₂ * c_base_full) * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy * M_other.prod := by
        have hperm := List.perm_cons_erase hu₂_mem
        let w := ((S.factors k₂).erase u₂).prod
        have hqk_mul : S.q k₂ = u₂ * w := by rw [S.q_eq k₂, hperm.prod_eq, List.prod_cons]
        have hw_ne : w ≠ 0 := fun hw0 => (hq_ne k₂).1 (by rw [hqk_mul, hw0, mul_zero])
        have hw_deg : u₂.totalDegree + w.totalDegree = D := by
          rw [← totalDegree_mul_eq (hu_ne k₂ u₂ hu₂_mem) hw_ne, ← hqk_mul, hq_degD k₂ hrk₂]
        have htop_k := homogeneousComponent_top_mul u₂ w
        rw [← hqk_mul, hw_deg, hu₂_eq2, hα₂'_eq, hQD_split k₂ hrk₂, Algebra.smul_def, MvPolynomial.algebraMap_eq] at htop_k
        refine ⟨MvPolynomial.C α₂' * MvPolynomial.homogeneousComponent w.totalDegree w, ?_⟩
        calc MvPolynomial.C (r k₂ * c_base_full) * MvPolynomial.X 0 ^ vx * MvPolynomial.X 1 ^ vy * M_other.prod
            = (MvPolynomial.C α₂' * (MvPolynomial.X 0 * MvPolynomial.X 1)) *
                MvPolynomial.homogeneousComponent w.totalDegree w := htop_k
          _ = MvPolynomial.X 0 * MvPolynomial.X 1 *
                (MvPolynomial.C α₂' * MvPolynomial.homogeneousComponent w.totalDegree w) := by ring
      have hvx : 1 ≤ vx := by
        by_contra hvx0
        have hvx' : vx = 0 := by omega
        have hx0_dvd : MvPolynomial.X 0 ∣
            MvPolynomial.C (r k₂ * c_base_full) * (List.replicate vy (MvPolynomial.X 1) ++ M_other).prod := by
          refine dvd_trans (dvd_mul_right (MvPolynomial.X 0) (MvPolynomial.X 1)) ?_
          simpa [hvx', mul_assoc] using hxy_dvd_k2
        have hx0_prime : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) :=
          mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.isHomogeneous_X F 0).totalDegree (MvPolynomial.X_ne_zero 0))
        rcases hx0_prime.dvd_or_dvd hx0_dvd with hC | hL
        · exact mul_ne_zero hrk₂ hc_bf (prime_dvd_C_eq_zero (MvPolynomial.isHomogeneous_X F 0) (MvPolynomial.X_ne_zero 0) hC)
        · obtain ⟨q, hq_mem, hq_dvd⟩ := prime_dvd_list_prod hx0_prime hL
          rcases List.mem_append.mp hq_mem with hrep | hm
          · rw [List.mem_replicate.mp hrep |>.2] at hq_dvd
            have hx1_prime : Prime (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) :=
              mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.isHomogeneous_X F 1).totalDegree (MvPolynomial.X_ne_zero 1))
            exact not_associated_X0_X1 (hx0_prime.associated_of_dvd hx1_prime hq_dvd)
          · obtain ⟨_, hm1, hm0, hmn0, _⟩ := hMo q hm
            have hqp : Prime q := mvPolynomial_prime_of_totalDegree_one (hm1.totalDegree hm0)
            exact hmn0 (hx0_prime.associated_of_dvd hqp hq_dvd).symm
      have hvy : 1 ≤ vy := by
        by_contra hvy0
        have hvy' : vy = 0 := by omega
        have hx1_dvd : MvPolynomial.X 1 ∣
            MvPolynomial.C (r k₂ * c_base_full) * (List.replicate vx (MvPolynomial.X 0) ++ M_other).prod := by
          refine dvd_trans (dvd_mul_left (MvPolynomial.X 1) (MvPolynomial.X 0)) ?_
          have heq := hxy_dvd_k2
          rw [hvy', pow_zero, mul_one] at heq
          simpa [List.prod_append, List.prod_replicate, mul_assoc, mul_left_comm, mul_comm] using heq
        have hx1_prime : Prime (MvPolynomial.X 1 : MvPolynomial (Fin 7) F) :=
          mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.isHomogeneous_X F 1).totalDegree (MvPolynomial.X_ne_zero 1))
        rcases hx1_prime.dvd_or_dvd hx1_dvd with hC | hL
        · exact mul_ne_zero hrk₂ hc_bf (prime_dvd_C_eq_zero (MvPolynomial.isHomogeneous_X F 1) (MvPolynomial.X_ne_zero 1) hC)
        · obtain ⟨q, hq_mem, hq_dvd⟩ := prime_dvd_list_prod hx1_prime hL
          rcases List.mem_append.mp hq_mem with hrep | hm
          · rw [List.mem_replicate.mp hrep |>.2] at hq_dvd
            have hx0_prime : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 7) F) :=
              mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.isHomogeneous_X F 0).totalDegree (MvPolynomial.X_ne_zero 0))
            exact not_associated_X0_X1 (hx1_prime.associated_of_dvd hx0_prime hq_dvd).symm
          · obtain ⟨_, hm1, hm0, _, hmn1⟩ := hMo q hm
            have hqp : Prime q := mvPolynomial_prime_of_totalDegree_one (hm1.totalDegree hm0)
            exact hmn1 (hx1_prime.associated_of_dvd hqp hq_dvd).symm
      refine orbit3a_five_xy_dvd_close hD3 hr_top hP_diff hcoord_span hc_bf hvx hvy (hD_sum'.trans hM₀_len)
        (fun ℓ hℓ => (hMo ℓ hℓ).2) fun k hrk => ?_
      exact orbit3a_five_decomp_pack hu_ne hrk (P k) (hP_def k hrk) (hq_degD k hrk) hc_bf hM₀
        (fun ℓ hℓ => (hMo ℓ hℓ).2) hMo_rev (hQD_split k hrk)
        (fun u hu => (hfac_info k hrk u hu).1) (hfac_xy k hrk) (hfac_dvd k hrk)
        (fun hall hk01 u hu => (hfac_info k hrk u hu).2.2.1 hall hk01)

/-- **Orbit 3a Arbitrary-Depth Lower Bound (`C_∞(Orbit 3a) ≥ 6`)** over every field `F`. -/
theorem orbit3a_unbounded_fanin_lb :
    ∀ (F : Type*) [Field F],
      ∀ (C : ArithCircuit F (Fin 7)),
        C.computes (orbitPolys F .orbit3a) → 6 ≤ C.productCount := by
  intro F _ C hC
  classical
  let S₀ : CircuitSeq F (Fin 7) C.productCount := C.toCircuitSeq
  have hS₀ : S₀.computes (orbitPolys F .orbit3a) := C.toCircuitSeq_computes _ hC
  let φ := orbit3aCoordEquiv F
  let S : CircuitSeq F (Fin 7) C.productCount :=
    { q := fun i => φ (S₀.q i)
      factors := fun i => (S₀.factors i).map φ
      q_eq := fun i => by
        change φ (S₀.q i) = ((S₀.factors i).map φ).prod
        rw [S₀.q_eq i, map_list_prod]
      factors_mem := fun i u hu => by
        obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
        have hm := Submodule.mem_map_of_mem (f := φ.toLinearMap) (S₀.factors_mem i u₀ hu₀)
        rw [Submodule.map_span] at hm
        refine Submodule.span_le.mpr ?_ hm
        rintro _ ⟨g, hg, rfl⟩
        rcases hg with (rfl | ⟨v, rfl⟩) | ⟨j, hj, rfl⟩
        · refine Submodule.span_mono Set.subset_union_left ?_
          change φ (1 : MvPolynomial (Fin 7) F) ∈ _
          rw [map_one]
          exact C_mem_span_affineSet 1
        · refine Submodule.span_mono Set.subset_union_left (mem_span_affineSet_of_totalDegree_le_one' ?_)
          change (orbit3aCoordEquiv F (MvPolynomial.X v)).totalDegree ≤ 1
          rw [orbit3aCoordEquiv_totalDegree]; simp
        · exact Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩) }
  have hS : S.computes (List.ofFn (orbit3aCoordFun F)) := fun f hf => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hf
    have hf0 : orbitFun F .orbit3a k ∈ orbitPolys F .orbit3a := by
      rw [orbitPolys_eq_orbitFun]; exact List.mem_ofFn.mpr ⟨k, rfl⟩
    have hm := Submodule.mem_map_of_mem (f := φ.toLinearMap) (hS₀ _ hf0)
    rw [Submodule.map_span] at hm
    change φ (orbitFun F .orbit3a k) ∈ _ at hm
    rw [orbit3aCoordFun_eq] at hm
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with (rfl | ⟨v, rfl⟩) | ⟨j, rfl⟩
    · refine Submodule.span_mono Set.subset_union_left ?_
      change φ (1 : MvPolynomial (Fin 7) F) ∈ _
      rw [map_one]
      exact C_mem_span_affineSet 1
    · refine Submodule.span_mono Set.subset_union_left (mem_span_affineSet_of_totalDegree_le_one' ?_)
      change (orbit3aCoordEquiv F (MvPolynomial.X v)).totalDegree ≤ 1
      rw [orbit3aCoordEquiv_totalDegree]; simp
    · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  obtain ⟨m', S', hm'_le, hS'_comp, hnonred⟩ :=
    reduce_circuitSeq_nonredundant F (Fin 7) C.productCount S (List.ofFn (orbit3aCoordFun F)) hS
  by_contra hlt6
  have hm'5 : m' ≤ 5 := by omega
  rcases Nat.lt_trichotomy m' 5 with hm4 | rfl | hm_gt
  · exact orbit3a_subcase_m_le_4 (by omega) S' hS'_comp fun i hi => hnonred i hi
  · exact orbit3a_five_contradiction S' hS'_comp fun i hi => hnonred i hi
  · omega

end Orbit3aMain

/-! ## Section 6: Strassen Upper Bound (`C_∞(M_2) ≤ 7`) & Main Exact Complexity Theorems (`C_∞(M_2) = 7`) -/

section MainM2Theorems

/-- **Strassen's 1969 7-Product Upper Bound (`C_∞(M_2) ≤ 7`)** holds over EVERY `[Field F]`
    (including `char(F) = 2`; no `(2 : F) ≠ 0` hypothesis). -/
theorem m2_strassen_upper_bound :
    ∀ (F : Type*) [Field F],
      ∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7 := by
  intro F _
  let x : Fin 8 → MvPolynomial (Fin 8) F := MvPolynomial.X
  let facs : Fin 7 → List (MvPolynomial (Fin 8) F) := fun i => match i with
    | 0 => [x 0 + x 3, x 4 + x 7]
    | 1 => [x 2 + x 3, x 4]
    | 2 => [x 0, x 5 - x 7]
    | 3 => [x 3, x 6 - x 4]
    | 4 => [x 0 + x 1, x 7]
    | 5 => [x 2 - x 0, x 4 + x 5]
    | 6 => [x 1 - x 3, x 6 + x 7]
  let S : CircuitSeq F (Fin 8) 7 :=
    { q := fun i => (facs i).prod
      factors := facs
      q_eq := fun _ => rfl
      factors_mem := fun i u hu => by
        have hx_mem : ∀ k : Fin 8, x k ∈ Submodule.span F (affineSet F (Fin 8) ∪ {(facs j).prod | j < i}) :=
          fun k => Submodule.span_mono Set.subset_union_left (X_mem_span_affineSet k)
        fin_cases i <;>
          (simp only [facs, List.mem_cons, List.not_mem_nil, or_false] at hu;
           rcases hu with rfl | rfl <;>
           first
             | exact hx_mem _
             | exact Submodule.add_mem _ (hx_mem _) (hx_mem _)
             | exact Submodule.sub_mem _ (hx_mem _) (hx_mem _)) }
  have hS : S.computes (m2Polys F) := by
    intro f hf
    have hq_mem : ∀ i : Fin 7, S.q i ∈ Submodule.span F (affineSet F (Fin 8) ∪ Set.range S.q) :=
      fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    simp only [m2Polys, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · have h11 : MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 6 =
          S.q 0 + S.q 3 - S.q 4 + S.q 6 := by simp [S, facs, x]; ring
      rw [h11]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (hq_mem 0) (hq_mem 3)) (hq_mem 4))
        (hq_mem 6)
    · have h12 : MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 5 + MvPolynomial.X 1 * MvPolynomial.X 7 =
          S.q 2 + S.q 4 := by simp [S, facs, x]; ring
      rw [h12]
      exact Submodule.add_mem _ (hq_mem 2) (hq_mem 4)
    · have h21 : MvPolynomial.X (2 : Fin 8) * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 6 =
          S.q 1 + S.q 3 := by simp [S, facs, x]; ring
      rw [h21]
      exact Submodule.add_mem _ (hq_mem 1) (hq_mem 3)
    · have h22 : MvPolynomial.X (2 : Fin 8) * MvPolynomial.X 5 + MvPolynomial.X 3 * MvPolynomial.X 7 =
          S.q 0 - S.q 1 + S.q 2 + S.q 5 := by simp [S, facs, x]; ring
      rw [h22]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (hq_mem 0) (hq_mem 1)) (hq_mem 2))
        (hq_mem 5)
  obtain ⟨C, hpc, hcomp⟩ := S.toArithCircuit (m2Polys F) hS
  exact ⟨C, hcomp, hpc⟩

/-- **Main Lower Bound (`7 ≤ C_∞(M_2)`) over EVERY field `F`** (any characteristic, including `2`),
    synthesizing Hyperplane Reduction (`Lemma E.18`), `GL_2(F)^3 ⋊ ℤ_2` 6-Orbit Classification,
    `Orbit 1` (`orbit1_unbounded_fanin_lb`), `Orbits 2/3b/4/5` (`orbit_e13_c_infty_ge_six`),
    and `Orbit 3a` (`orbit3a_unbounded_fanin_lb`). -/
theorem m2_unbounded_fanin_lb :
    ∀ (F : Type*) [Field F],
      ∀ (C : ArithCircuit F (Fin 8)), C.computes (m2Polys F) → 7 ≤ C.productCount := by
  intro F _ C hC
  obtain ⟨hpos, ℓ, hℓ_hom, hℓ_ne, S', hS'⟩ := lemma_e18_hyperplane_reduction F C hC
  obtain ⟨orb, horb⟩ := m2_hyperplane_six_orbits F ℓ hℓ_hom hℓ_ne
  obtain ⟨S'', hS''⟩ := horb (C.productCount - 1) ⟨S', hS'⟩
  obtain ⟨C', hC'_pc, hC'_comp⟩ := S''.toArithCircuit (orbitPolys F orb) hS''
  have h6 : 6 ≤ C'.productCount := by
    cases orb
    · exact orbit1_unbounded_fanin_lb F C' hC'_comp
    · exact orbit_e13_c_infty_ge_six F .orbit2 (by simp) C' hC'_comp
    · exact orbit3a_unbounded_fanin_lb F C' hC'_comp
    · exact orbit_e13_c_infty_ge_six F .orbit3b (by simp) C' hC'_comp
    · exact orbit_e13_c_infty_ge_six F .orbit4 (by simp) C' hC'_comp
    · exact orbit_e13_c_infty_ge_six F .orbit5 (by simp) C' hC'_comp
  omega

/-- **Exact Unbounded Fan-In Arithmetic Circuit Complexity `C_∞(M_2) = 7` over EVERY field `F`.** -/
theorem m2_unbounded_fanin_exact :
    ∀ (F : Type*) [Field F],
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7) :=
  fun F _ => ⟨m2_unbounded_fanin_lb F, m2_strassen_upper_bound F⟩

/-- `C_∞(M_2) = 7` over every field of characteristic `2` (`(2 : F) = 0`). -/
theorem m2_unbounded_fanin_exact_char_two :
    ∀ (F : Type*) [Field F], (2 : F) = 0 →
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7) :=
  fun F _ _ => m2_unbounded_fanin_exact F

/-- `C_∞(M_2) = 7` over `𝔽₂ = ZMod 2`. -/
theorem m2_unbounded_fanin_exact_F2 :
    (∀ C : ArithCircuit (ZMod 2) (Fin 8), C.computes (m2Polys (ZMod 2)) → 7 ≤ C.productCount) ∧
    (∃ C : ArithCircuit (ZMod 2) (Fin 8), C.computes (m2Polys (ZMod 2)) ∧ C.productCount = 7) :=
  m2_unbounded_fanin_exact (ZMod 2)

/-- Original statement, kept for compatibility: `7 ≤ C_∞(M_2)` over fields with `(2 : F) ≠ 0`. -/
theorem m2_unbounded_fanin_lb_char_ne_two :
    ∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      ∀ (C : ArithCircuit F (Fin 8)), C.computes (m2Polys F) → 7 ≤ C.productCount :=
  fun F _ _ => m2_unbounded_fanin_lb F

/-- Original statement, kept for compatibility: `C_∞(M_2) = 7` over fields with `(2 : F) ≠ 0`. -/
theorem m2_unbounded_fanin_exact_char_ne_two :
    ∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7) :=
  fun F _ _ => m2_unbounded_fanin_exact F

/-- **Exact Unbounded Fan-In Arithmetic Circuit Complexity `C_∞(M_2) = 7`**
    over every field `F` of characteristic zero (`[Field F] [CharZero F]`). -/
theorem m2_unbounded_fanin_exact_char_zero :
    ∀ (F : Type*) [Field F] [CharZero F],
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7) :=
  fun F _ _ => m2_unbounded_fanin_exact F

end MainM2Theorems

end UnboundedFanInM2
