import UnboundedFanInM2.Elimination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Module 3: `M_2` Hyperplane Reduction (`Lemma E.18`) & 6-Orbit Classification

Formalization over every field `F` (including `𝔽_2`):
1. `M2Orbit`, `m2Polys`, `orbitPolys`, and affine hyperplane restriction `m2Restrict`.
2. `reduce_circuitSeq_nonredundant`: reduction of any `CircuitSeq` to non-redundant product gates (`m' ≤ m`).
3. `lemma_e18_hyperplane_reduction`: `1 ≤ C.productCount` and reduction from `m2Polys F` to `m2Restrict F ℓ`
   using `C.productCount - 1` product gates.
4. `m2_hyperplane_six_orbits`: `GL_2(F)^3 ⋊ ℤ_2` invariance and complete 6-orbit partition over every `[Field F]`.
-/

namespace UnboundedFanInM2

open Matrix Submodule Module BigOperators

/-! ## Section 1: `M_2` Polynomials, Canonical Orbits, and Variable Insertion/Deletion -/

section M2Definitions

/-- The 6 canonical `GL_2(F)^3 ⋊ ℤ_2` hyperplane orbits of `M_2|_{ker ℓ}`. -/
inductive M2Orbit
  | orbit1
  | orbit2
  | orbit3a
  | orbit3b
  | orbit4
  | orbit5
  deriving DecidableEq, Repr

/-- `2 × 2` matrix multiplication outputs `[c11, c12, c21, c22]` over `Fin 8`
    (`0..3 = a11, a12, a21, a22`, `4..7 = b11, b12, b21, b22`). -/
noncomputable def m2Polys (F : Type*) [CommRing F] : List (MvPolynomial (Fin 8) F) :=
  let a11 := MvPolynomial.X (0 : Fin 8)
  let a12 := MvPolynomial.X (1 : Fin 8)
  let a21 := MvPolynomial.X (2 : Fin 8)
  let a22 := MvPolynomial.X (3 : Fin 8)
  let b11 := MvPolynomial.X (4 : Fin 8)
  let b12 := MvPolynomial.X (5 : Fin 8)
  let b21 := MvPolynomial.X (6 : Fin 8)
  let b22 := MvPolynomial.X (7 : Fin 8)
  [a11 * b11 + a12 * b21, a11 * b12 + a12 * b22, a21 * b11 + a22 * b21, a21 * b12 + a22 * b22]

/-- Order-preserving inclusion `Fin 7 → Fin 8` skipping index `k`. -/
def insertIdx (k : Fin 8) (j : Fin 7) : Fin 8 :=
  ⟨if j.val < k.val then j.val else j.val + 1, by split_ifs <;> omega⟩

/-- Partial inverse projection `Fin 8 → Fin 7` dropping index `k`. -/
def dropIdx (k v : Fin 8) : Fin 7 :=
  ⟨if v.val < k.val then v.val else if v.val = k.val then 0 else v.val - 1, by split_ifs <;> omega⟩

lemma insertIdx_ne (k : Fin 8) (j : Fin 7) : insertIdx k j ≠ k := by
  intro h
  have := congrArg Fin.val h
  simp only [insertIdx] at this
  split_ifs at this <;> omega

lemma dropIdx_insertIdx (k : Fin 8) (j : Fin 7) : dropIdx k (insertIdx k j) = j := by
  ext
  simp only [dropIdx, insertIdx]
  split_ifs <;> omega

lemma insertIdx_dropIdx {k v : Fin 8} (hv : v ≠ k) : insertIdx k (dropIdx k v) = v := by
  have hv' : v.val ≠ k.val := fun h => hv (Fin.ext h)
  ext
  simp only [insertIdx, dropIdx]
  split_ifs <;> omega

lemma insertIdx_strictMono (k : Fin 8) : StrictMono (insertIdx k) := by
  intro a b hab
  simp only [insertIdx, Fin.lt_def] at hab ⊢
  split_ifs <;> omega

/-- Substitute variable `k : Fin 8` by `r : MvPolynomial (Fin 7) F` and re-index `v ≠ k` into `Fin 7`. -/
noncomputable def dropSubstHom (F : Type*) [CommRing F] (k : Fin 8)
    (r : MvPolynomial (Fin 7) F) : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 7) F :=
  MvPolynomial.aeval fun v => if v = k then r else MvPolynomial.X (dropIdx k v)

/-- Canonical `M_2` polynomials restricted to each of the 6 hyperplane orbits in `Fin 7`. -/
noncomputable def orbitPolys (F : Type*) [CommRing F] : M2Orbit → List (MvPolynomial (Fin 7) F)
  | .orbit1 => (m2Polys F).map (dropSubstHom F 3 0)
  | .orbit2 => (m2Polys F).map (dropSubstHom F 3 (-MvPolynomial.X 0))
  | .orbit3a => (m2Polys F).map (dropSubstHom F 7 (-MvPolynomial.X 0))
  | .orbit3b => (m2Polys F).map (dropSubstHom F 4 (-MvPolynomial.X 0))
  | .orbit4 => (m2Polys F).map (dropSubstHom F 4 (-(MvPolynomial.X 0 + MvPolynomial.X 3)))
  | .orbit5 => (m2Polys F).map
      (dropSubstHom F 7 (-(MvPolynomial.X 0 + MvPolynomial.X 3 + MvPolynomial.X 4)))

lemma dropSubstHom_X_ne {F : Type*} [CommRing F] (k : Fin 8) (r : MvPolynomial (Fin 7) F)
    {v : Fin 8} (hv : v ≠ k) :
    dropSubstHom F k r (MvPolynomial.X v) = MvPolynomial.X (dropIdx k v) := by
  simp [dropSubstHom, hv]

lemma dropSubstHom_X_eq {F : Type*} [CommRing F] (k : Fin 8) (r : MvPolynomial (Fin 7) F) :
    dropSubstHom F k r (MvPolynomial.X k) = r := by
  simp [dropSubstHom]

lemma dropSubstHom_X_insertIdx {F : Type*} [CommRing F] (k : Fin 8) (r : MvPolynomial (Fin 7) F)
    (j : Fin 7) :
    dropSubstHom F k r (MvPolynomial.X (insertIdx k j)) = MvPolynomial.X j := by
  rw [dropSubstHom_X_ne k r (insertIdx_ne k j), dropIdx_insertIdx]

lemma dropSubstHom_rename_insertIdx {F : Type*} [CommRing F] (k : Fin 8)
    (r : MvPolynomial (Fin 7) F) (p : MvPolynomial (Fin 7) F) :
    dropSubstHom F k r (MvPolynomial.rename (insertIdx k) p) = p := by
  dsimp only [dropSubstHom]
  rw [MvPolynomial.aeval_rename]
  refine aeval_eq_self_of_vars fun j _ => ?_
  simp [insertIdx_ne k j, dropIdx_insertIdx]

/-- Largest variable index `i : Fin 8` with nonzero linear coefficient in `ℓ` (or `7` if none). -/
noncomputable def pivotMax {F : Type*} [Field F] (ℓ : MvPolynomial (Fin 8) F) : Fin 8 :=
  let _ := Classical.propDecidable
  let S := Finset.univ.filter (fun i : Fin 8 => ℓ.coeff (Finsupp.single i 1) ≠ 0)
  if h : S.Nonempty then S.max' h else 7

lemma pivotMax_coeff_ne_zero {F : Type*} [Field F] {ℓ : MvPolynomial (Fin 8) F}
    (hhom : ℓ.IsHomogeneous 1) (hℓ : ℓ ≠ 0) :
    ℓ.coeff (Finsupp.single (pivotMax ℓ) 1) ≠ 0 := by
  classical
  have hex : ∃ i : Fin 8, ℓ.coeff (Finsupp.single i 1) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hℓ
    have hdeg : ℓ.totalDegree ≤ 1 := by
      rcases eq_or_ne ℓ 0 with rfl | _
      · simp
      · exact le_of_eq (hhom.totalDegree hℓ)
    have hsum := eq_C_add_sum_X_of_totalDegree_le_one hdeg
    have hc0 : ℓ.coeff 0 = 0 := by
      have hm := hhom.coeff_eq_zero (d := (0 : Fin 8 →₀ ℕ)) (by simp)
      exact hm
    rw [hsum, hc0, map_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ => by simp [hnone i]
  let S := Finset.univ.filter (fun i : Fin 8 => ℓ.coeff (Finsupp.single i 1) ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  have hmax_eq : pivotMax ℓ = S.max' hS := by
    simp [pivotMax, S, dif_pos hS]
  rw [hmax_eq]
  exact (Finset.mem_filter.mp hmem).2

/-- Homogeneous substitution eliminating `ℓ = 0` by solving for `X (pivotMax ℓ)`. -/
noncomputable def m2RestrictMap (F : Type*) [Field F] (ℓ : MvPolynomial (Fin 8) F) :
    MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 7) F :=
  let p := pivotMax ℓ
  let cp := ℓ.coeff (Finsupp.single p 1)
  let r : MvPolynomial (Fin 7) F :=
    ∑ j : Fin 7, MvPolynomial.C (-(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1))) *
      MvPolynomial.X j
  dropSubstHom F p r

/-- Hyperplane restriction `M_2|_{ker ℓ}` in 7 remaining variables. -/
noncomputable def m2Restrict (F : Type*) [Field F] (ℓ : MvPolynomial (Fin 8) F) :
    List (MvPolynomial (Fin 7) F) :=
  (m2Polys F).map (m2RestrictMap F ℓ)

private lemma sum_fin8_split {M : Type*} [AddCommMonoid M] (p : Fin 8) (f : Fin 8 → M) :
    ∑ i : Fin 8, f i = f p + ∑ j : Fin 7, f (insertIdx p j) := by
  let e : Option (Fin 7) ≃ Fin 8 :=
    { toFun := fun o => match o with | none => p | some j => insertIdx p j
      invFun := fun i => if i = p then none else some (dropIdx p i)
      left_inv := fun o => by
        cases o with
        | none => simp
        | some j => simp [insertIdx_ne p j, dropIdx_insertIdx]
      right_inv := fun i => by
        by_cases hi : i = p
        · subst hi; simp
        · simp [hi, insertIdx_dropIdx hi] }
  rw [← Equiv.sum_comp e]
  simp [Fintype.sum_option, e]

lemma m2RestrictMap_eq_zero_self {F : Type*} [Field F] {ℓ : MvPolynomial (Fin 8) F}
    (hhom : ℓ.IsHomogeneous 1) (hℓ : ℓ ≠ 0) :
    m2RestrictMap F ℓ ℓ = 0 := by
  let p := pivotMax ℓ
  let cp := ℓ.coeff (Finsupp.single p 1)
  have hcp : cp ≠ 0 := pivotMax_coeff_ne_zero hhom hℓ
  have hdeg : ℓ.totalDegree ≤ 1 := le_of_eq (hhom.totalDegree hℓ)
  have hc0 : ℓ.coeff 0 = 0 := hhom.coeff_eq_zero (d := 0) (by simp)
  have hℓ_eq : ℓ = ∑ i : Fin 8, MvPolynomial.C (ℓ.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
    have hsum := eq_C_add_sum_X_of_totalDegree_le_one hdeg
    rw [hc0, map_zero, zero_add] at hsum
    exact hsum
  nth_rw 2 [hℓ_eq]
  rw [map_sum, sum_fin8_split p]
  have hterm : ∀ j : Fin 7, m2RestrictMap F ℓ (MvPolynomial.X (insertIdx p j)) = MvPolynomial.X j :=
    fun j => dropSubstHom_X_insertIdx p _ j
  simp only [map_mul, algHom_map_C, hterm]
  dsimp only [m2RestrictMap]
  rw [dropSubstHom_X_eq]
  change MvPolynomial.C cp *
      (∑ j : Fin 7, MvPolynomial.C (-(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1))) *
        MvPolynomial.X j) +
      ∑ j : Fin 7, MvPolynomial.C (ℓ.coeff (Finsupp.single (insertIdx p j) 1)) * MvPolynomial.X j = 0
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_assoc, ← map_mul]
  have hcoeff : cp * -(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1)) =
      -(ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by
    calc cp * -(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1))
        = -((cp * cp⁻¹) * ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by ring
      _ = -(1 * ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by rw [mul_inv_cancel₀ hcp]
      _ = -(ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by ring
  rw [hcoeff, map_neg, neg_mul, neg_add_cancel]

end M2Definitions

/-! ## Section 2: Non-Redundant `CircuitSeq` Reduction & `Lemma E.18` -/

section LemmaE18

/-- Removing any product gate that lies in the span of affine terms and earlier gates. -/
theorem reduce_circuitSeq_nonredundant :
    ∀ (F V : Type*) [Field F] (m : ℕ) (S : CircuitSeq F V m) (target : List (MvPolynomial V F)),
      S.computes target →
      ∃ (m' : ℕ) (S' : CircuitSeq F V m'),
        m' ≤ m ∧ S'.computes target ∧
        ∀ i : Fin m', S'.q i ∉ Submodule.span F (affineSet F V ∪ {S'.q j | j < i}) := by
  intro F V _ m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S target hcomp
    by_cases hnr : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F V ∪ {S.q j | j < i})
    · exact ⟨m, S, le_rfl, hcomp, hnr⟩
    · push Not at hnr
      obtain ⟨i₀, hi₀_mem⟩ := hnr
      cases m with
      | zero => exact Fin.elim0 i₀
      | succ n =>
        let q₁ : Fin n → MvPolynomial V F := fun k => S.q (i₀.succAbove k)
        let fac₁ : Fin n → List (MvPolynomial V F) := fun k => S.factors (i₀.succAbove k)
        have hq₁_lt : ∀ {j : Fin (n + 1)} {k : Fin n}, j < i₀.succAbove k →
            S.q j ∈ Submodule.span F (affineSet F V ∪ {q₁ j' | j' < k}) := by
          intro j k hjk
          by_cases hji : j = i₀
          · rw [hji]
            refine Submodule.span_le.mpr ?_ hi₀_mem
            intro x hx
            rcases hx with hx | ⟨j', hj', rfl⟩
            · exact Submodule.subset_span (Or.inl hx)
            · have hj'_ne : j' ≠ i₀ := ne_of_lt hj'
              obtain ⟨j'', rfl⟩ := Fin.exists_succAbove_eq hj'_ne
              have hj''_lt : j'' < k :=
                Fin.succAbove_lt_succAbove_iff.mp (lt_trans hj' (hji ▸ hjk))
              exact Submodule.subset_span (Or.inr ⟨j'', hj''_lt, rfl⟩)
          · obtain ⟨j'', rfl⟩ := Fin.exists_succAbove_eq hji
            have hj''_lt : j'' < k := Fin.succAbove_lt_succAbove_iff.mp hjk
            exact Submodule.subset_span (Or.inr ⟨j'', hj''_lt, rfl⟩)
        have hfac₁ : ∀ k : Fin n, ∀ u ∈ fac₁ k,
            u ∈ Submodule.span F (affineSet F V ∪ {q₁ j | j < k}) := by
          intro k u hu
          refine Submodule.span_le.mpr ?_ (S.factors_mem (i₀.succAbove k) u hu)
          intro x hx
          rcases hx with hx | ⟨j, hj, rfl⟩
          · exact Submodule.subset_span (Or.inl hx)
          · exact hq₁_lt hj
        let S₁ : CircuitSeq F V n :=
          { q := q₁
            factors := fac₁
            q_eq := fun k => S.q_eq (i₀.succAbove k)
            factors_mem := hfac₁ }
        have hcomp₁ : S₁.computes target := by
          intro f hf
          refine Submodule.span_le.mpr ?_ (hcomp f hf)
          intro x hx
          rcases hx with hx | ⟨j, rfl⟩
          · exact Submodule.subset_span (Or.inl hx)
          · by_cases hji : j = i₀
            · subst hji
              refine Submodule.span_le.mpr ?_ hi₀_mem
              intro y hy
              rcases hy with hy | ⟨j', hj', rfl⟩
              · exact Submodule.subset_span (Or.inl hy)
              · obtain ⟨j'', rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hj')
                exact Submodule.subset_span (Or.inr ⟨j'', rfl⟩)
            · obtain ⟨j'', rfl⟩ := Fin.exists_succAbove_eq hji
              exact Submodule.subset_span (Or.inr ⟨j'', rfl⟩)
        obtain ⟨m', S', hm'_le, hcomp', hnr'⟩ := ih n (Nat.lt_succ_self n) S₁ target hcomp₁
        exact ⟨m', S', le_trans hm'_le (Nat.le_succ n), hcomp', hnr'⟩

private lemma m2_c11_totalDegree_ge_two {F : Type*} [Field F] :
    2 ≤ (MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 4 +
      MvPolynomial.X (1 : Fin 8) * MvPolynomial.X 6 : MvPolynomial (Fin 8) F).totalDegree := by
  let d : Fin 8 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1
  have hc : (MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 4 +
      MvPolynomial.X (1 : Fin 8) * MvPolynomial.X 6 : MvPolynomial (Fin 8) F).coeff d = 1 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h04 : MvPolynomial.X (0 : Fin 8) * MvPolynomial.X (4 : Fin 8) =
        (MvPolynomial.monomial d (1 : F)) := by
      simp [d, MvPolynomial.X, MvPolynomial.monomial_mul]
    have h16 : MvPolynomial.X (1 : Fin 8) * MvPolynomial.X (6 : Fin 8) =
        (MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 6 1) (1 : F)) := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [h04, h16, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (1 : Fin 8) 1 + Finsupp.single (6 : Fin 8) 1 ≠ d := by
      intro h
      have := congrArg (fun f => f 0) h
      simp [d] at this
    simp [hne]
  have hsupp : d ∈ (MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 4 +
      MvPolynomial.X (1 : Fin 8) * MvPolynomial.X 6 : MvPolynomial (Fin 8) F).support := by
    rw [MvPolynomial.mem_support_iff, hc]
    exact one_ne_zero
  have hle := MvPolynomial.le_totalDegree hsupp
  have hdeg : (d.sum fun _ e => e) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp [Finsupp.sum_single_index]
  omega

/-- Pad a `CircuitSeq` from `k` to `m` (`k ≤ m`) using zero product gates `[0]`. -/
private noncomputable def padCircuitSeq {F V : Type*} [CommRing F] {k m : ℕ} (hkm : k ≤ m)
    (S : CircuitSeq F V k) : CircuitSeq F V m where
  q i := if h : i.val < k then S.q ⟨i.val, h⟩ else 0
  factors i := if h : i.val < k then S.factors ⟨i.val, h⟩ else [0]
  q_eq i := by
    by_cases h : i.val < k
    · simp [h, S.q_eq]
    · simp [h]
  factors_mem i u hu := by
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte] at hu
      refine Submodule.span_le.mpr ?_ (S.factors_mem ⟨i.val, h⟩ u hu)
      intro x hx
      rcases hx with hx | ⟨j, hj, rfl⟩
      · exact Submodule.subset_span (Or.inl hx)
      · refine Submodule.subset_span (Or.inr ⟨⟨j.val, lt_of_lt_of_le j.isLt hkm⟩, hj, ?_⟩)
        simp [j.isLt]
    · simp only [h, ↓reduceDIte, List.mem_singleton] at hu
      subst hu
      exact Submodule.zero_mem _

private lemma padCircuitSeq_computes {F V : Type*} [CommRing F] {k m : ℕ} (hkm : k ≤ m)
    {S : CircuitSeq F V k} {target : List (MvPolynomial V F)} (hc : S.computes target) :
    (padCircuitSeq hkm S).computes target := by
  intro f hf
  refine Submodule.span_le.mpr ?_ (hc f hf)
  intro x hx
  rcases hx with hx | ⟨j, rfl⟩
  · exact Submodule.subset_span (Or.inl hx)
  · refine Submodule.subset_span (Or.inr ⟨⟨j.val, lt_of_lt_of_le j.isLt hkm⟩, ?_⟩)
    simp [padCircuitSeq, j.isLt]

/-- **`Lemma E.18` (Hyperplane Reduction over EVERY field `F`):**
    Any `ArithCircuit` computing `m2Polys F` has `1 ≤ productCount`, and there exists a
    nonzero linear form `ℓ` (`IsHomogeneous 1`, `ℓ ≠ 0`) together with a `CircuitSeq` of
    `C.productCount - 1` gates computing `m2Restrict F ℓ`. -/
theorem lemma_e18_hyperplane_reduction :
    ∀ (F : Type*) [Field F] (C : ArithCircuit F (Fin 8)),
      C.computes (m2Polys F) →
      1 ≤ C.productCount ∧
      ∃ (ℓ : MvPolynomial (Fin 8) F),
        ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧
        ∃ S' : CircuitSeq F (Fin 7) (C.productCount - 1),
          S'.computes (m2Restrict F ℓ) := by
  intro F _ C hc
  obtain ⟨m', S', hm'_le, hS'_comp, hnr⟩ :=
    reduce_circuitSeq_nonredundant F (Fin 8) C.productCount C.toCircuitSeq (m2Polys F)
      (C.toCircuitSeq_computes _ hc)
  have hm'_pos : 1 ≤ m' := by
    by_contra hm0
    have hm_eq0 : m' = 0 := by omega
    subst hm_eq0
    have hc11 : MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 4 +
        MvPolynomial.X (1 : Fin 8) * MvPolynomial.X 6 ∈
        Submodule.span F (affineSet F (Fin 8)) := by
      have hmem := hS'_comp (MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 4 +
        MvPolynomial.X (1 : Fin 8) * MvPolynomial.X 6) (by simp [m2Polys])
      have hset : affineSet F (Fin 8) ∪ Set.range S'.q = affineSet F (Fin 8) := by
        ext x
        simp only [Set.mem_union, Set.mem_range, or_iff_left_iff_imp]
        rintro ⟨i, _⟩
        exact Fin.elim0 i
      rwa [hset] at hmem
    have hdeg1 : (MvPolynomial.X (0 : Fin 8) * MvPolynomial.X 4 +
        MvPolynomial.X (1 : Fin 8) * MvPolynomial.X 6 : MvPolynomial (Fin 8) F).totalDegree ≤ 1 := by
      refine totalDegree_le_one_of_mem_span_affine_const ?_ hc11
      intro g hg
      rcases hg with rfl | ⟨v, rfl⟩
      · simp
      · exact (MvPolynomial.isHomogeneous_X F v).totalDegree_le
    have hge2 := m2_c11_totalDegree_ge_two (F := F)
    omega
  refine ⟨le_trans hm'_pos hm'_le, ?_⟩
  let i0 : Fin m' := ⟨0, hm'_pos⟩
  have hfac0_aff : ∀ u ∈ S'.factors i0, u ∈ Submodule.span F (affineSet F (Fin 8)) := by
    intro u hu
    have hmem := S'.factors_mem i0 u hu
    have hset : affineSet F (Fin 8) ∪ {S'.q j | j < i0} = affineSet F (Fin 8) := by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, or_iff_left_iff_imp]
      rintro ⟨j, hj, _⟩
      exact absurd hj (by simp [i0, Fin.lt_def])
    rwa [hset] at hmem
  have hfac0_deg : ∀ u ∈ S'.factors i0, u.totalDegree ≤ 1 := fun u hu => by
    refine totalDegree_le_one_of_mem_span_affine_const ?_ (hfac0_aff u hu)
    intro g hg
    rcases hg with rfl | ⟨v, rfl⟩
    · simp
    · exact (MvPolynomial.isHomogeneous_X F v).totalDegree_le
  have hex_u0 : ∃ u₀ ∈ S'.factors i0,
      (∑ i : Fin 8, MvPolynomial.C (u₀.coeff (Finsupp.single i 1)) * MvPolynomial.X i) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hconst : ∀ u ∈ S'.factors i0, ∃ c : F, u = MvPolynomial.C c := by
      intro u hu
      refine ⟨u.coeff 0, ?_⟩
      have hsum := eq_C_add_sum_X_of_totalDegree_le_one (hfac0_deg u hu)
      rw [hnone u hu, add_zero] at hsum
      exact hsum
    have hq0_const : S'.q i0 ∈ Submodule.span F (affineSet F (Fin 8)) := by
      rw [S'.q_eq i0]
      have hprod_const : ∀ l : List (MvPolynomial (Fin 8) F),
          (∀ u ∈ l, ∃ c : F, u = MvPolynomial.C c) → ∃ c : F, l.prod = MvPolynomial.C c := by
        intro l hl
        induction l with
        | nil => exact ⟨1, by simp⟩
        | cons x xs ih =>
          obtain ⟨cx, rfl⟩ := hl x (by simp)
          obtain ⟨cxs, hxs⟩ := ih fun y hy => hl y (by simp [hy])
          exact ⟨cx * cxs, by simp [hxs]⟩
      obtain ⟨c, hc0⟩ := hprod_const (S'.factors i0) hconst
      rw [hc0]
      exact C_mem_span_affineSet c
    apply hnr i0
    exact Submodule.span_mono Set.subset_union_left hq0_const
  obtain ⟨u₀, hu₀_mem, hℓ_ne⟩ := hex_u0
  let ℓ : MvPolynomial (Fin 8) F :=
    ∑ i : Fin 8, MvPolynomial.C (u₀.coeff (Finsupp.single i 1)) * MvPolynomial.X i
  have hℓ_hom : ℓ.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  have hℓ_coeff : ∀ i : Fin 8, ℓ.coeff (Finsupp.single i 1) = u₀.coeff (Finsupp.single i 1) := by
    intro i
    simp only [ℓ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
        intro h
        have := congrArg (fun f => f j) h
        simp [hji] at this
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let p := pivotMax ℓ
  let cp := ℓ.coeff (Finsupp.single p 1)
  have hcp_ne : cp ≠ 0 := pivotMax_coeff_ne_zero hℓ_hom hℓ_ne
  let c0 : F := u₀.coeff 0
  let r0 : MvPolynomial (Fin 7) F :=
    ∑ j : Fin 7, MvPolynomial.C (-(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1))) *
      MvPolynomial.X j
  let r_aff : MvPolynomial (Fin 7) F := MvPolynomial.C (-(cp⁻¹ * c0)) + r0
  let φ : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 7) F := dropSubstHom F p r_aff
  let φ0 : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 7) F := m2RestrictMap F ℓ
  have hφ_u0 : φ u₀ = 0 := by
    have hu₀_eq : u₀ = MvPolynomial.C c0 + ℓ :=
      eq_C_add_sum_X_of_totalDegree_le_one (hfac0_deg u₀ hu₀_mem)
    rw [hu₀_eq, map_add, algHom_map_C]
    have hℓ_eq : ℓ = ∑ i : Fin 8, MvPolynomial.C (ℓ.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
      dsimp only [ℓ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hℓ_coeff i]
    have hφℓ : φ ℓ = MvPolynomial.C (-c0) := by
      conv_lhs => rw [hℓ_eq]
      rw [map_sum, sum_fin8_split p]
      simp only [map_mul, algHom_map_C]
      have hφ_p : φ (MvPolynomial.X p) = r_aff := dropSubstHom_X_eq p r_aff
      have hφ_ins : ∀ j : Fin 7, φ (MvPolynomial.X (insertIdx p j)) = MvPolynomial.X j :=
        fun j => dropSubstHom_X_insertIdx p r_aff j
      rw [hφ_p]
      simp_rw [hφ_ins]
      change MvPolynomial.C cp * (MvPolynomial.C (-(cp⁻¹ * c0)) + r0) +
          ∑ j : Fin 7, MvPolynomial.C (ℓ.coeff (Finsupp.single (insertIdx p j) 1)) * MvPolynomial.X j =
        MvPolynomial.C (-c0)
      rw [mul_add, ← map_mul]
      have hc0_id : cp * -(cp⁻¹ * c0) = -c0 := by
        calc cp * -(cp⁻¹ * c0) = -((cp * cp⁻¹) * c0) := by ring
          _ = -(1 * c0) := by rw [mul_inv_cancel₀ hcp_ne]
          _ = -c0 := by ring
      rw [hc0_id, add_assoc]
      have hr0_cancel : MvPolynomial.C cp * r0 +
          ∑ j : Fin 7, MvPolynomial.C (ℓ.coeff (Finsupp.single (insertIdx p j) 1)) * MvPolynomial.X j = 0 := by
        dsimp only [r0]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← mul_assoc, ← map_mul]
        have hcj : cp * -(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1)) =
            -(ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by
          calc cp * -(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1))
              = -((cp * cp⁻¹) * ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by ring
            _ = -(1 * ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by rw [mul_inv_cancel₀ hcp_ne]
            _ = -(ℓ.coeff (Finsupp.single (insertIdx p j) 1)) := by ring
        rw [hcj, map_neg, neg_mul, neg_add_cancel]
      rw [hr0_cancel, add_zero]
    rw [hφℓ, ← map_add, add_neg_cancel, map_zero]
  have hφ_q0 : φ (S'.q i0) = 0 := by
    rw [S'.q_eq i0, map_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨u₀, hu₀_mem, hφ_u0⟩)
  have hφ_aff : ∀ g ∈ affineSet F (Fin 8), φ g ∈ Submodule.span F (affineSet F (Fin 7)) := by
    intro g hg
    rcases hg with rfl | ⟨v, rfl⟩
    · simp only [map_one]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · by_cases hvp : v = p
      · rw [hvp]
        dsimp only [φ]
        rw [dropSubstHom_X_eq]
        dsimp only [r_aff]
        apply Submodule.add_mem
        · exact C_mem_span_affineSet _
        · refine Submodule.sum_mem _ fun j _ => ?_
          rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
          exact Submodule.smul_mem _ _ (X_mem_span_affineSet j)
      · dsimp only [φ]
        rw [dropSubstHom_X_ne p r_aff hvp]
        exact X_mem_span_affineSet _
  let k := m' - 1
  have hk_succ : k + 1 = m' := by omega
  let S_sub : CircuitSeq F (Fin 7) k :=
    { q := fun j => φ (S'.q ⟨j.val + 1, by omega⟩)
      factors := fun j => (S'.factors ⟨j.val + 1, by omega⟩).map φ
      q_eq := fun j => by rw [S'.q_eq ⟨j.val + 1, by omega⟩, map_list_prod]
      factors_mem := fun j u' hu' => by
        simp only [List.mem_map] at hu'
        obtain ⟨u, hu, rfl⟩ := hu'
        have hmap := Submodule.mem_map_of_mem (f := φ.toLinearMap)
          (S'.factors_mem ⟨j.val + 1, by omega⟩ u hu)
        rw [Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨g, hg, rfl⟩
        rcases hg with hg | ⟨j', hj', rfl⟩
        · exact Submodule.span_mono Set.subset_union_left (hφ_aff g hg)
        · by_cases hj'0 : j'.val = 0
          · have hj'eq : j' = i0 := Fin.ext hj'0
            rw [hj'eq, AlgHom.toLinearMap_apply, hφ_q0]
            exact Submodule.zero_mem _
          · have hj'_pos : 1 ≤ j'.val := Nat.one_le_iff_ne_zero.mpr hj'0
            have hj'_lt : j'.val - 1 < j.val := by
              change j'.val < j.val + 1 at hj'
              omega
            refine Submodule.subset_span (Or.inr ⟨⟨j'.val - 1, lt_trans hj'_lt j.isLt⟩, hj'_lt, ?_⟩)
            have hidx : (⟨(j'.val - 1) + 1, by omega⟩ : Fin m') = j' :=
              Fin.ext (Nat.sub_add_cancel hj'_pos)
            simp [hidx] }
  have hdiff_aff : ∀ g ∈ m2Polys F, φ g - φ0 g ∈ Submodule.span F (affineSet F (Fin 7)) := by
    intro g hg
    have hmul_aff : ∀ i₁ i₂ : Fin 8,
        φ (MvPolynomial.X i₁ * MvPolynomial.X i₂) - φ0 (MvPolynomial.X i₁ * MvPolynomial.X i₂) ∈
        Submodule.span F (affineSet F (Fin 7)) := by
      intro i₁ i₂
      let a : Fin 8 → F := fun i => if i = p then -(cp⁻¹ * c0) else 0
      have hstep : ∀ i : Fin 8, φ (MvPolynomial.X i) = MvPolynomial.C (a i) + φ0 (MvPolynomial.X i) := by
        intro i
        by_cases hip : i = p
        · rw [hip]
          dsimp only [φ, φ0, m2RestrictMap, a]
          simp only [ite_true]
          rw [dropSubstHom_X_eq, dropSubstHom_X_eq]
        · dsimp only [φ, φ0, m2RestrictMap, a]
          simp only [hip, ite_false]
          rw [dropSubstHom_X_ne p r_aff hip, dropSubstHom_X_ne p _ hip, map_zero, zero_add]
      rw [map_mul, map_mul, hstep i₁, hstep i₂]
      have hexp : (MvPolynomial.C (a i₁) + φ0 (MvPolynomial.X i₁)) *
          (MvPolynomial.C (a i₂) + φ0 (MvPolynomial.X i₂)) -
          φ0 (MvPolynomial.X i₁) * φ0 (MvPolynomial.X i₂) =
          MvPolynomial.C (a i₁ * a i₂) +
          a i₁ • φ0 (MvPolynomial.X i₂) +
          a i₂ • φ0 (MvPolynomial.X i₁) := by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
        ring
      rw [hexp]
      have hφ0_X : ∀ i : Fin 8, φ0 (MvPolynomial.X i) ∈ Submodule.span F (affineSet F (Fin 7)) := by
        intro i
        by_cases hip : i = p
        · rw [hip]
          dsimp only [φ0, m2RestrictMap]
          rw [dropSubstHom_X_eq]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
          exact Submodule.smul_mem _ _ (X_mem_span_affineSet j)
        · dsimp only [φ0, m2RestrictMap]
          rw [dropSubstHom_X_ne p _ hip]
          exact X_mem_span_affineSet _
      exact Submodule.add_mem _ (Submodule.add_mem _ (C_mem_span_affineSet _)
        (Submodule.smul_mem _ _ (hφ0_X i₂))) (Submodule.smul_mem _ _ (hφ0_X i₁))
    simp only [m2Polys, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
    · rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ (hmul_aff _ _) (hmul_aff _ _)
  have hS_sub_comp : S_sub.computes (m2Restrict F ℓ) := by
    intro f hf
    simp only [m2Restrict, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    have hφg : φ g ∈ Submodule.span F (affineSet F (Fin 7) ∪ Set.range S_sub.q) := by
      have hmap := Submodule.mem_map_of_mem (f := φ.toLinearMap) (hS'_comp g hg)
      rw [Submodule.map_span] at hmap
      refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with hx | ⟨j, rfl⟩
      · exact Submodule.span_mono Set.subset_union_left (hφ_aff x hx)
      · by_cases hj0 : j.val = 0
        · have hjeq : j = i0 := Fin.ext hj0
          rw [hjeq, AlgHom.toLinearMap_apply, hφ_q0]
          exact Submodule.zero_mem _
        · have hj_pos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
          refine Submodule.subset_span (Or.inr ⟨⟨j.val - 1, by omega⟩, ?_⟩)
          have hidx : (⟨(j.val - 1) + 1, by omega⟩ : Fin m') = j :=
            Fin.ext (Nat.sub_add_cancel hj_pos)
          simp [S_sub, hidx]
    have hdiff : φ g - φ0 g ∈ Submodule.span F (affineSet F (Fin 7) ∪ Set.range S_sub.q) :=
      Submodule.span_mono Set.subset_union_left (hdiff_aff g hg)
    have hsub := Submodule.sub_mem _ hφg hdiff
    simpa [φ0] using hsub
  have hk_le : k ≤ C.productCount - 1 := by omega
  exact ⟨ℓ, hℓ_hom, hℓ_ne, padCircuitSeq hk_le S_sub, padCircuitSeq_computes hk_le hS_sub_comp⟩

end LemmaE18

/-! ## Section 3: `GL_2(F)^3 ⋊ ℤ_2` Symmetry & Complete 6-Orbit Classification -/

section SixOrbits

/-- Canonical linear form `ℓ` in `MvPolynomial (Fin 8) F` representing each of the 6 orbits. -/
noncomputable def canonHyperplane (F : Type*) [CommRing F] : M2Orbit → MvPolynomial (Fin 8) F
  | .orbit1 => MvPolynomial.X 3
  | .orbit2 => MvPolynomial.X 0 + MvPolynomial.X 3
  | .orbit3a => MvPolynomial.X 0 + MvPolynomial.X 7
  | .orbit3b => MvPolynomial.X 0 + MvPolynomial.X 4
  | .orbit4 => MvPolynomial.X 0 + MvPolynomial.X 3 + MvPolynomial.X 4
  | .orbit5 => MvPolynomial.X 0 + MvPolynomial.X 3 + MvPolynomial.X 4 + MvPolynomial.X 7

private lemma coeff_X_single {F : Type*} [CommRing F] (i j : Fin 8) :
    (MvPolynomial.X i : MvPolynomial (Fin 8) F).coeff (Finsupp.single j 1) =
      if i = j then 1 else 0 := by
  rw [MvPolynomial.coeff_X]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
      intro h
      have := congrArg (fun f => f i) h
      simp [hij] at this
    simp [hne, hij]

private lemma pivotMax_eq_of {F : Type*} [Field F] {ℓ : MvPolynomial (Fin 8) F} {p : Fin 8}
    (hp : ℓ.coeff (Finsupp.single p 1) ≠ 0)
    (hmax : ∀ i : Fin 8, p < i → ℓ.coeff (Finsupp.single i 1) = 0) :
    pivotMax ℓ = p := by
  classical
  let S := Finset.univ.filter (fun i : Fin 8 => ℓ.coeff (Finsupp.single i 1) ≠ 0)
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
  have hS : S.Nonempty := ⟨p, hpS⟩
  have hmax_eq : S.max' hS = p := by
    apply le_antisymm
    · refine Finset.max'_le S hS p fun i hi => ?_
      by_contra hlt
      exact (Finset.mem_filter.mp hi).2 (hmax i (lt_of_not_ge hlt))
    · exact Finset.le_max' S p hpS
  simpa [pivotMax, S, dif_pos hS] using hmax_eq

private lemma sum_fin7_eq {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ j : Fin 7, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_seven, add_assoc]

lemma m2Restrict_canonHyperplane (F : Type*) [Field F] (orb : M2Orbit) :
    m2Restrict F (canonHyperplane F orb) = orbitPolys F orb := by
  cases orb
  · have hp : pivotMax (canonHyperplane F .orbit1) = 3 := by
      refine pivotMax_eq_of (by simp [canonHyperplane, coeff_X_single]) fun i hi => ?_
      fin_cases i <;> simp_all [canonHyperplane, coeff_X_single]
    simp only [m2Restrict, orbitPolys]
    refine List.map_congr_left fun g _ => ?_
    dsimp only [m2RestrictMap]
    rw [hp]
    congr 1
    rw [sum_fin7_eq]
    simp [canonHyperplane, coeff_X_single, insertIdx]
  · have hp : pivotMax (canonHyperplane F .orbit2) = 3 := by
      refine pivotMax_eq_of (by simp [canonHyperplane, coeff_X_single]) fun i hi => ?_
      fin_cases i <;> simp_all [canonHyperplane, coeff_X_single]
    simp only [m2Restrict, orbitPolys]
    refine List.map_congr_left fun g _ => ?_
    dsimp only [m2RestrictMap]
    rw [hp]
    congr 1
    rw [sum_fin7_eq]
    simp [canonHyperplane, coeff_X_single, insertIdx]
  · have hp : pivotMax (canonHyperplane F .orbit3a) = 7 := by
      refine pivotMax_eq_of (by simp [canonHyperplane, coeff_X_single]) fun i hi => ?_
      fin_cases i <;> simp_all [canonHyperplane, coeff_X_single]
    simp only [m2Restrict, orbitPolys]
    refine List.map_congr_left fun g _ => ?_
    dsimp only [m2RestrictMap]
    rw [hp]
    congr 1
    rw [sum_fin7_eq]
    simp [canonHyperplane, coeff_X_single, insertIdx]
  · have hp : pivotMax (canonHyperplane F .orbit3b) = 4 := by
      refine pivotMax_eq_of (by simp [canonHyperplane, coeff_X_single]) fun i hi => ?_
      fin_cases i <;> simp_all [canonHyperplane, coeff_X_single]
    simp only [m2Restrict, orbitPolys]
    refine List.map_congr_left fun g _ => ?_
    dsimp only [m2RestrictMap]
    rw [hp]
    congr 1
    rw [sum_fin7_eq]
    simp [canonHyperplane, coeff_X_single, insertIdx]
  · have hp : pivotMax (canonHyperplane F .orbit4) = 4 := by
      refine pivotMax_eq_of (by simp [canonHyperplane, coeff_X_single]) fun i hi => ?_
      fin_cases i <;> simp_all [canonHyperplane, coeff_X_single]
    simp only [m2Restrict, orbitPolys]
    refine List.map_congr_left fun g _ => ?_
    dsimp only [m2RestrictMap]
    rw [hp]
    congr 2
    rw [sum_fin7_eq]
    simp [canonHyperplane, coeff_X_single, insertIdx]
    ring
  · have hp : pivotMax (canonHyperplane F .orbit5) = 7 := by
      refine pivotMax_eq_of (by simp [canonHyperplane, coeff_X_single]) fun i hi => ?_
      fin_cases i <;> simp_all [canonHyperplane, coeff_X_single]
    simp only [m2Restrict, orbitPolys]
    refine List.map_congr_left fun g _ => ?_
    dsimp only [m2RestrictMap]
    rw [hp]
    congr 2
    rw [sum_fin7_eq]
    simp [canonHyperplane, coeff_X_single, insertIdx]
    ring

/-- Transport a `CircuitSeq` along an `AlgEquiv` of `MvPolynomial (Fin 8) F` that preserves
    degree-1 homogeneity and maps `m2Polys F` into `Submodule.span F (m2Polys F)`. -/
private lemma m2Restrict_transport {F : Type*} [Field F]
    (φ : MvPolynomial (Fin 8) F ≃ₐ[F] MvPolynomial (Fin 8) F)
    (hφ_hom : ∀ v : Fin 8, (φ.symm (MvPolynomial.X v)).IsHomogeneous 1)
    (hφ_m2 : ∀ g ∈ m2Polys F, φ g ∈ Submodule.span F {x | x ∈ m2Polys F})
    {ℓ : MvPolynomial (Fin 8) F} (hhom : ℓ.IsHomogeneous 1) (hℓ : ℓ ≠ 0) :
    ∀ k, (∃ S : CircuitSeq F (Fin 7) k, S.computes (m2Restrict F ℓ)) →
      ∃ S' : CircuitSeq F (Fin 7) k, S'.computes (m2Restrict F (φ.symm ℓ)) := by
  intro k ⟨S, hS⟩
  let ℓ' := φ.symm ℓ
  have hℓ'_hom : ℓ'.IsHomogeneous 1 := by
    have hdeg : ℓ.totalDegree ≤ 1 := hhom.totalDegree_le
    have hc0 : ℓ.coeff 0 = 0 := hhom.coeff_eq_zero (d := 0) (by simp)
    have hℓ_eq : ℓ = ∑ i : Fin 8, MvPolynomial.C (ℓ.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
      have hsum := eq_C_add_sum_X_of_totalDegree_le_one hdeg
      rw [hc0, map_zero, zero_add] at hsum
      exact hsum
    dsimp only [ℓ']
    rw [hℓ_eq, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ => ?_
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
    exact (hφ_hom i).C_mul _
  have hℓ'_ne : ℓ' ≠ 0 := fun h => hℓ (by simpa [ℓ'] using congrArg φ h)
  let p := pivotMax ℓ
  let cp := ℓ.coeff (Finsupp.single p 1)
  have hcp : cp ≠ 0 := pivotMax_coeff_ne_zero hhom hℓ
  let ψ : MvPolynomial (Fin 7) F →ₐ[F] MvPolynomial (Fin 7) F :=
    (m2RestrictMap F ℓ').comp ((φ.symm : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 8) F).comp
      (MvPolynomial.rename (insertIdx p)))
  have hcomm : ψ.comp (m2RestrictMap F ℓ) =
      (m2RestrictMap F ℓ').comp (φ.symm : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 8) F) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.coe_comp, Function.comp_apply]
    by_cases hvp : v = p
    · rw [hvp]
      let r : MvPolynomial (Fin 7) F :=
        ∑ j : Fin 7, MvPolynomial.C (-(cp⁻¹ * ℓ.coeff (Finsupp.single (insertIdx p j) 1))) *
          MvPolynomial.X j
      have hm2_p : m2RestrictMap F ℓ (MvPolynomial.X p) = r := by
        dsimp only [m2RestrictMap]
        exact dropSubstHom_X_eq p _
      rw [hm2_p]
      dsimp only [ψ]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom, Function.comp_apply]
      have hℓ_sub : MvPolynomial.X p - MvPolynomial.rename (insertIdx p) r = cp⁻¹ • ℓ := by
        have hdeg : ℓ.totalDegree ≤ 1 := hhom.totalDegree_le
        have hc0 : ℓ.coeff 0 = 0 := hhom.coeff_eq_zero (d := 0) (by simp)
        have hℓ_eq : ℓ = ∑ i : Fin 8, MvPolynomial.C (ℓ.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
          have hsum := eq_C_add_sum_X_of_totalDegree_le_one hdeg
          rw [hc0, map_zero, zero_add] at hsum
          exact hsum
        rw [hℓ_eq, sum_fin8_split p]
        dsimp only [r]
        rw [map_sum]
        simp_rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
        rw [smul_add, Finset.smul_sum]
        have h1 : cp⁻¹ • (MvPolynomial.C (ℓ.coeff (Finsupp.single p 1)) * MvPolynomial.X p) =
            MvPolynomial.X p := by
          change cp⁻¹ • (MvPolynomial.C cp * MvPolynomial.X p) = MvPolynomial.X p
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hcp, map_one, one_mul]
        rw [h1, sub_eq_add_neg, add_right_inj, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, ← neg_mul]
        congr 1
        rw [← map_neg, neg_neg]
      have hsub_zero : m2RestrictMap F ℓ' (φ.symm (MvPolynomial.X p - MvPolynomial.rename (insertIdx p) r)) = 0 := by
        rw [hℓ_sub, map_smul, map_smul]
        change cp⁻¹ • m2RestrictMap F ℓ' ℓ' = 0
        rw [m2RestrictMap_eq_zero_self hℓ'_hom hℓ'_ne, smul_zero]
      rw [map_sub, map_sub, sub_eq_zero] at hsub_zero
      exact hsub_zero.symm
    · have hm2_v : m2RestrictMap F ℓ (MvPolynomial.X v) = MvPolynomial.X (dropIdx p v) :=
        dropSubstHom_X_ne p _ hvp
      rw [hm2_v]
      dsimp only [ψ]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom, Function.comp_apply,
        MvPolynomial.rename_X, insertIdx_dropIdx hvp]
  have hψ_aff : ∀ g ∈ affineSet F (Fin 7), ψ g ∈ Submodule.span F (affineSet F (Fin 7)) := by
    intro g hg
    rcases hg with rfl | ⟨j, rfl⟩
    · simp only [map_one]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · dsimp only [ψ]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom, Function.comp_apply,
        MvPolynomial.rename_X]
      change (m2RestrictMap F ℓ') (φ.symm (MvPolynomial.X (insertIdx p j))) ∈ _
      have h1 := hφ_hom (insertIdx p j)
      have hsum := eq_C_add_sum_X_of_totalDegree_le_one h1.totalDegree_le
      have hc0 : (φ.symm (MvPolynomial.X (insertIdx p j))).coeff 0 = 0 :=
        h1.coeff_eq_zero (d := 0) (by simp)
      rw [hc0, map_zero, zero_add] at hsum
      rw [hsum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_mul, algHom_map_C, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      apply Submodule.smul_mem
      by_cases hip : i = pivotMax ℓ'
      · rw [hip]
        dsimp only [m2RestrictMap]
        rw [dropSubstHom_X_eq]
        refine Submodule.sum_mem _ fun j' _ => ?_
        rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (X_mem_span_affineSet j')
      · dsimp only [m2RestrictMap]
        rw [dropSubstHom_X_ne _ _ hip]
        exact X_mem_span_affineSet _
  let S' : CircuitSeq F (Fin 7) k :=
    { q := fun i => ψ (S.q i)
      factors := fun i => (S.factors i).map ψ
      q_eq := fun i => by rw [S.q_eq i, map_list_prod]
      factors_mem := fun i u' hu' => by
        simp only [List.mem_map] at hu'
        obtain ⟨u, hu, rfl⟩ := hu'
        have hmap := Submodule.mem_map_of_mem (f := ψ.toLinearMap) (S.factors_mem i u hu)
        rw [Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨g, hg, rfl⟩
        rcases hg with hg | ⟨j, hj, rfl⟩
        · exact Submodule.span_mono Set.subset_union_left (hψ_aff g hg)
        · exact Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩) }
  refine ⟨S', fun f hf => ?_⟩
  simp only [m2Restrict, List.mem_map] at hf
  obtain ⟨h, hh, rfl⟩ := hf
  have hφh : φ h ∈ Submodule.span F {x | x ∈ m2Polys F} := hφ_m2 h hh
  have hm_span : m2RestrictMap F ℓ (φ h) ∈ Submodule.span F {x | x ∈ m2Restrict F ℓ} := by
    have hmap := Submodule.mem_map_of_mem (f := (m2RestrictMap F ℓ).toLinearMap) hφh
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨g, hg, rfl⟩
    exact Submodule.subset_span (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hS_mem : m2RestrictMap F ℓ (φ h) ∈ Submodule.span F (affineSet F (Fin 7) ∪ Set.range S.q) := by
    refine Submodule.span_le.mpr ?_ hm_span
    intro x hx
    exact hS x hx
  have hmap := Submodule.mem_map_of_mem (f := ψ.toLinearMap) hS_mem
  rw [Submodule.map_span] at hmap
  have hEq : ψ (m2RestrictMap F ℓ (φ h)) = m2RestrictMap F ℓ' h := by
    have hc := AlgHom.congr_fun hcomm (φ h)
    simpa [ℓ'] using hc
  rw [← hEq]
  refine Submodule.span_le.mpr ?_ hmap
  rintro _ ⟨g, hg, rfl⟩
  rcases hg with hg | ⟨j, rfl⟩
  · exact Submodule.span_mono Set.subset_union_left (hψ_aff g hg)
  · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

/-- Symbolic `2 × 2` matrices `A` and `B` in `MvPolynomial (Fin 8) F`. -/
noncomputable def varMatA (F : Type*) [CommRing F] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F) :=
  !![MvPolynomial.X 0, MvPolynomial.X 1; MvPolynomial.X 2, MvPolynomial.X 3]

noncomputable def varMatB (F : Type*) [CommRing F] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F) :=
  !![MvPolynomial.X 4, MvPolynomial.X 5; MvPolynomial.X 6, MvPolynomial.X 7]

/-- Linear form `tr(U A + V B)` in `MvPolynomial (Fin 8) F`. -/
noncomputable def matPairPoly {F : Type*} [CommRing F] (U V : Matrix (Fin 2) (Fin 2) F) :
    MvPolynomial (Fin 8) F :=
  MvPolynomial.C (U 0 0) * MvPolynomial.X 0 + MvPolynomial.C (U 1 0) * MvPolynomial.X 1 +
  MvPolynomial.C (U 0 1) * MvPolynomial.X 2 + MvPolynomial.C (U 1 1) * MvPolynomial.X 3 +
  MvPolynomial.C (V 0 0) * MvPolynomial.X 4 + MvPolynomial.C (V 1 0) * MvPolynomial.X 5 +
  MvPolynomial.C (V 0 1) * MvPolynomial.X 6 + MvPolynomial.C (V 1 1) * MvPolynomial.X 7

lemma matPairPoly_isHomogeneous {F : Type*} [CommRing F] (U V : Matrix (Fin 2) (Fin 2) F) :
    (matPairPoly U V).IsHomogeneous 1 := by
  dsimp only [matPairPoly]
  repeat' apply MvPolynomial.IsHomogeneous.add
  all_goals exact MvPolynomial.isHomogeneous_C_mul_X _ _

lemma exists_matPairPoly_of_isHomogeneous_one {F : Type*} [CommRing F]
    {ℓ : MvPolynomial (Fin 8) F} (hhom : ℓ.IsHomogeneous 1) :
    ∃ U V : Matrix (Fin 2) (Fin 2) F, ℓ = matPairPoly U V := by
  let c : Fin 8 → F := fun i => ℓ.coeff (Finsupp.single i 1)
  refine ⟨!![c 0, c 2; c 1, c 3], !![c 4, c 6; c 5, c 7], ?_⟩
  have hsum := eq_C_add_sum_X_of_totalDegree_le_one hhom.totalDegree_le
  have hc0 : ℓ.coeff 0 = 0 := hhom.coeff_eq_zero (d := 0) (by simp)
  rw [hc0, map_zero, zero_add, Fin.sum_univ_eight] at hsum
  rw [hsum]
  simp [matPairPoly, c, add_assoc]

lemma matPairPoly_eq_zero_iff {F : Type*} [CommRing F] [Nontrivial F]
    (U V : Matrix (Fin 2) (Fin 2) F) :
    matPairPoly U V = 0 ↔ U = 0 ∧ V = 0 := by
  constructor
  · intro h
    have hcoeff : ∀ i : Fin 8, (matPairPoly U V).coeff (Finsupp.single i 1) = 0 := fun i => by
      simp [h]
    have hc := fun i => by
      have hi := hcoeff i
      simp only [matPairPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_X_single,
        mul_ite, mul_one, mul_zero] at hi
      exact hi
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
    simp only [Fin.reduceEq, ite_false, add_zero, zero_add, ite_true] at h0 h1 h2 h3 h4 h5 h6 h7
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> assumption
  · rintro ⟨rfl, rfl⟩
    simp [matPairPoly]

lemma matPairPoly_canonHyperplane {F : Type*} [CommRing F] (orb : M2Orbit) :
    match orb with
    | .orbit1 => canonHyperplane F .orbit1 = matPairPoly !![0, 0; 0, 1] 0
    | .orbit2 => canonHyperplane F .orbit2 = matPairPoly 1 0
    | .orbit3a => canonHyperplane F .orbit3a = matPairPoly !![1, 0; 0, 0] !![0, 0; 0, 1]
    | .orbit3b => canonHyperplane F .orbit3b = matPairPoly !![1, 0; 0, 0] !![1, 0; 0, 0]
    | .orbit4 => canonHyperplane F .orbit4 = matPairPoly 1 !![1, 0; 0, 0]
    | .orbit5 => canonHyperplane F .orbit5 = matPairPoly 1 1 := by
  cases orb <;> simp [canonHyperplane, matPairPoly, add_assoc]

/-- Algebra endomorphism induced by `(A, B) ↦ (X * A * Y, Yinv * B * Z)`. -/
noncomputable def glActHom (F : Type*) [CommRing F]
    (X Y Yinv Z : Matrix (Fin 2) (Fin 2) F) :
    MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 8) F :=
  let XA := X.map MvPolynomial.C * varMatA F * Y.map MvPolynomial.C
  let YB := Yinv.map MvPolynomial.C * varMatB F * Z.map MvPolynomial.C
  MvPolynomial.aeval fun i => match i.val with
    | 0 => XA 0 0
    | 1 => XA 0 1
    | 2 => XA 1 0
    | 3 => XA 1 1
    | 4 => YB 0 0
    | 5 => YB 0 1
    | 6 => YB 1 0
    | _ => YB 1 1

private lemma varMatA_map_glActHom {F : Type*} [CommRing F]
    (X Y Yinv Z : Matrix (Fin 2) (Fin 2) F) :
    (varMatA F).map (glActHom F X Y Yinv Z) =
      X.map MvPolynomial.C * varMatA F * Y.map MvPolynomial.C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [varMatA, glActHom]

private lemma varMatB_map_glActHom {F : Type*} [CommRing F]
    (X Y Yinv Z : Matrix (Fin 2) (Fin 2) F) :
    (varMatB F).map (glActHom F X Y Yinv Z) =
      Yinv.map MvPolynomial.C * varMatB F * Z.map MvPolynomial.C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [varMatB, glActHom]

private lemma matrix_map_C_mul {F : Type*} [CommRing F]
    (A B : Matrix (Fin 2) (Fin 2) F) :
    (A * B).map (MvPolynomial.C : F → MvPolynomial (Fin 8) F) =
      A.map MvPolynomial.C * B.map MvPolynomial.C := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_algHom_mul {F : Type*} [CommRing F]
    (φ : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 8) F)
    (A B : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F)) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_algHom_C {F : Type*} [CommRing F]
    (φ : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 8) F)
    (A : Matrix (Fin 2) (Fin 2) F) :
    (A.map MvPolynomial.C).map φ = A.map MvPolynomial.C := by
  ext i j
  simp [algHom_map_C]

private lemma matrix_map_C_one {F : Type*} [CommRing F] :
    (1 : Matrix (Fin 2) (Fin 2) F).map (MvPolynomial.C : F → MvPolynomial (Fin 8) F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma glActHom_comp {F : Type*} [CommRing F]
    (X₁ Y₁ Yinv₁ Z₁ X₂ Y₂ Yinv₂ Z₂ : Matrix (Fin 2) (Fin 2) F) :
    (glActHom F X₁ Y₁ Yinv₁ Z₁).comp (glActHom F X₂ Y₂ Yinv₂ Z₂) =
      glActHom F (X₂ * X₁) (Y₁ * Y₂) (Yinv₂ * Yinv₁) (Z₁ * Z₂) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  have hA : ((varMatA F).map (glActHom F X₂ Y₂ Yinv₂ Z₂)).map (glActHom F X₁ Y₁ Yinv₁ Z₁) =
      (X₂ * X₁).map MvPolynomial.C * varMatA F * (Y₁ * Y₂).map MvPolynomial.C := by
    rw [varMatA_map_glActHom, matrix_map_algHom_mul, matrix_map_algHom_mul,
      matrix_map_algHom_C, matrix_map_algHom_C, varMatA_map_glActHom,
      matrix_map_C_mul, matrix_map_C_mul]
    simp only [Matrix.mul_assoc]
  have hB : ((varMatB F).map (glActHom F X₂ Y₂ Yinv₂ Z₂)).map (glActHom F X₁ Y₁ Yinv₁ Z₁) =
      (Yinv₂ * Yinv₁).map MvPolynomial.C * varMatB F * (Z₁ * Z₂).map MvPolynomial.C := by
    rw [varMatB_map_glActHom, matrix_map_algHom_mul, matrix_map_algHom_mul,
      matrix_map_algHom_C, matrix_map_algHom_C, varMatB_map_glActHom,
      matrix_map_C_mul, matrix_map_C_mul]
    simp only [Matrix.mul_assoc]
  have hAij := fun a b => congrArg (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F) => M a b) hA
  have hBij := fun a b => congrArg (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F) => M a b) hB
  fin_cases i
  · simpa [varMatA, glActHom] using hAij 0 0
  · simpa [varMatA, glActHom] using hAij 0 1
  · simpa [varMatA, glActHom] using hAij 1 0
  · simpa [varMatA, glActHom] using hAij 1 1
  · simpa [varMatB, glActHom] using hBij 0 0
  · simpa [varMatB, glActHom] using hBij 0 1
  · simpa [varMatB, glActHom] using hBij 1 0
  · simpa [varMatB, glActHom] using hBij 1 1

private lemma glActHom_one {F : Type*} [CommRing F] :
    glActHom F 1 1 1 1 = AlgHom.id F (MvPolynomial (Fin 8) F) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp [glActHom, matrix_map_C_one, varMatA, varMatB]

/-- Invertible `GL_2(F)^3` action `(A, B) ↦ (X A Y, Y⁻¹ B Z)` as an `AlgEquiv`. -/
noncomputable def glActAlgEquiv {F : Type*} [CommRing F]
    (X Xinv Y Yinv Z Zinv : Matrix (Fin 2) (Fin 2) F)
    (hX1 : X * Xinv = 1) (hX2 : Xinv * X = 1)
    (hY1 : Y * Yinv = 1) (hY2 : Yinv * Y = 1)
    (hZ1 : Z * Zinv = 1) (hZ2 : Zinv * Z = 1) :
    MvPolynomial (Fin 8) F ≃ₐ[F] MvPolynomial (Fin 8) F :=
  let f := glActHom F X Y Yinv Z
  { toFun := f
    invFun := glActHom F Xinv Yinv Y Zinv
    left_inv := fun p => by
      change ((glActHom F Xinv Yinv Y Zinv).comp (glActHom F X Y Yinv Z)) p = p
      rw [glActHom_comp, hX1, hY2, hZ2, glActHom_one]
      rfl
    right_inv := fun p => by
      change ((glActHom F X Y Yinv Z).comp (glActHom F Xinv Yinv Y Zinv)) p = p
      rw [glActHom_comp, hX2, hY1, hZ1, glActHom_one]
      rfl
    map_mul' := f.map_mul
    map_add' := f.map_add
    commutes' := f.commutes }

private lemma glActAlgEquiv_apply {F : Type*} [CommRing F]
    (X Xinv Y Yinv Z Zinv : Matrix (Fin 2) (Fin 2) F)
    (hX1 : X * Xinv = 1) (hX2 : Xinv * X = 1)
    (hY1 : Y * Yinv = 1) (hY2 : Yinv * Y = 1)
    (hZ1 : Z * Zinv = 1) (hZ2 : Zinv * Z = 1)
    (p : MvPolynomial (Fin 8) F) :
    glActAlgEquiv X Xinv Y Yinv Z Zinv hX1 hX2 hY1 hY2 hZ1 hZ2 p =
      glActHom F X Y Yinv Z p := rfl

private lemma glActAlgEquiv_symm_apply {F : Type*} [CommRing F]
    (X Xinv Y Yinv Z Zinv : Matrix (Fin 2) (Fin 2) F)
    (hX1 : X * Xinv = 1) (hX2 : Xinv * X = 1)
    (hY1 : Y * Yinv = 1) (hY2 : Yinv * Y = 1)
    (hZ1 : Z * Zinv = 1) (hZ2 : Zinv * Z = 1)
    (p : MvPolynomial (Fin 8) F) :
    (glActAlgEquiv X Xinv Y Yinv Z Zinv hX1 hX2 hY1 hY2 hZ1 hZ2).symm p =
      glActHom F Xinv Yinv Y Zinv p := rfl

private lemma matPairPoly_eq_trace {F : Type*} [CommRing F]
    (U V : Matrix (Fin 2) (Fin 2) F) :
    matPairPoly U V = (U.map MvPolynomial.C * varMatA F).trace +
      (V.map MvPolynomial.C * varMatB F).trace := by
  simp [matPairPoly, Matrix.trace, Matrix.mul_apply, varMatA, varMatB, Fin.sum_univ_two]
  ring

private lemma glActHom_matPairPoly {F : Type*} [CommRing F]
    (X Y Yinv Z U V : Matrix (Fin 2) (Fin 2) F) :
    glActHom F X Y Yinv Z (matPairPoly U V) = matPairPoly (Y * U * X) (Z * V * Yinv) := by
  rw [matPairPoly_eq_trace, map_add, AddMonoidHom.map_trace, AddMonoidHom.map_trace,
    matrix_map_algHom_mul, matrix_map_algHom_mul, matrix_map_algHom_C, matrix_map_algHom_C,
    varMatA_map_glActHom, varMatB_map_glActHom]
  have h1 : (U.map MvPolynomial.C * (X.map MvPolynomial.C * varMatA F * Y.map MvPolynomial.C)).trace =
      ((Y * U * X).map MvPolynomial.C * varMatA F).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, matrix_map_C_mul, matrix_map_C_mul]
    simp only [Matrix.mul_assoc]
  have h2 : (V.map MvPolynomial.C * (Yinv.map MvPolynomial.C * varMatB F * Z.map MvPolynomial.C)).trace =
      ((Z * V * Yinv).map MvPolynomial.C * varMatB F).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, matrix_map_C_mul, matrix_map_C_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, ← matPairPoly_eq_trace]

private lemma glActHom_m2Polys {F : Type*} [CommRing F]
    (X Y Yinv Z : Matrix (Fin 2) (Fin 2) F) (hY : Y * Yinv = 1) :
    ∀ g ∈ m2Polys F, glActHom F X Y Yinv Z g ∈ Submodule.span F {x | x ∈ m2Polys F} := by
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F) := varMatA F * varMatB F
  have hM_mem : ∀ i j : Fin 2, M i j ∈ m2Polys F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, m2Polys, varMatA, varMatB, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_map : M.map (glActHom F X Y Yinv Z) =
      X.map (MvPolynomial.C (σ := Fin 8)) * M * Z.map MvPolynomial.C := by
    dsimp only [M]
    rw [matrix_map_algHom_mul, varMatA_map_glActHom, varMatB_map_glActHom]
    calc (X.map MvPolynomial.C * varMatA F * Y.map MvPolynomial.C) *
          (Yinv.map MvPolynomial.C * varMatB F * Z.map MvPolynomial.C)
        = X.map MvPolynomial.C * (varMatA F * (Y * Yinv).map MvPolynomial.C * varMatB F) * Z.map MvPolynomial.C := by
          rw [matrix_map_C_mul]; simp only [Matrix.mul_assoc]
      _ = X.map MvPolynomial.C * (varMatA F * varMatB F) * Z.map MvPolynomial.C := by
          rw [hY, matrix_map_C_one, Matrix.mul_one]
  intro g hg
  have hg_entry : ∃ r c : Fin 2, g = M r c := by
    simp only [m2Polys, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp [M, varMatA, varMatB, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨0, 1, by simp [M, varMatA, varMatB, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, 0, by simp [M, varMatA, varMatB, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, 1, by simp [M, varMatA, varMatB, Matrix.mul_apply, Fin.sum_univ_two]⟩
  obtain ⟨r, c, rfl⟩ := hg_entry
  let K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F) :=
    X.map MvPolynomial.C * M * Z.map MvPolynomial.C
  have hrc : glActHom F X Y Yinv Z (M r c) = K r c :=
    congrArg (fun T : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F) => T r c) hM_map
  rw [hrc]
  dsimp only [K]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [mul_right_comm, ← map_mul, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hM_mem j i))

/-- Swap involution `(A, B) ↦ (Bᵀ, Aᵀ)` as an `AlgEquiv`. -/
noncomputable def transposeAlgEquiv (F : Type*) [CommRing F] :
    MvPolynomial (Fin 8) F ≃ₐ[F] MvPolynomial (Fin 8) F :=
  let sw : Fin 8 → Fin 8 := fun i => match i.val with
    | 0 => 4 | 1 => 6 | 2 => 5 | 3 => 7
    | 4 => 0 | 5 => 2 | 6 => 1 | _ => 3
  have hsw : Function.Involutive sw := fun i => by fin_cases i <;> rfl
  let f : MvPolynomial (Fin 8) F →ₐ[F] MvPolynomial (Fin 8) F := MvPolynomial.rename sw
  { toFun := f
    invFun := f
    left_inv := fun p => by
      have h : sw ∘ sw = id := funext hsw
      change (f.comp f) p = p
      dsimp only [f]
      rw [AlgHom.comp_apply, MvPolynomial.rename_rename, h, MvPolynomial.rename_id_apply]
    right_inv := fun p => by
      have h : sw ∘ sw = id := funext hsw
      change (f.comp f) p = p
      dsimp only [f]
      rw [AlgHom.comp_apply, MvPolynomial.rename_rename, h, MvPolynomial.rename_id_apply]
    map_mul' := f.map_mul
    map_add' := f.map_add
    commutes' := f.commutes }

private lemma transposeAlgEquiv_matPairPoly {F : Type*} [CommRing F]
    (U V : Matrix (Fin 2) (Fin 2) F) :
    (transposeAlgEquiv F).symm (matPairPoly U V) = matPairPoly Vᵀ Uᵀ := by
  change MvPolynomial.rename _ (matPairPoly U V) = matPairPoly Vᵀ Uᵀ
  simp [matPairPoly]
  ring

private lemma transposeAlgEquiv_m2Polys {F : Type*} [CommRing F] :
    ∀ g ∈ m2Polys F, transposeAlgEquiv F g ∈ Submodule.span F {x | x ∈ m2Polys F} := by
  intro g hg
  simp only [m2Polys, List.mem_cons, List.not_mem_nil, or_false] at hg
  change MvPolynomial.rename _ g ∈ _
  rcases hg with rfl | rfl | rfl | rfl
  · refine Submodule.subset_span ?_
    simp [m2Polys, mul_comm]
  · refine Submodule.subset_span ?_
    simp [m2Polys, mul_comm]
  · refine Submodule.subset_span ?_
    simp [m2Polys, mul_comm]
  · refine Submodule.subset_span ?_
    simp [m2Polys, mul_comm]

private lemma isHomogeneous_mul_C_mat {F : Type*} [CommRing F]
    (P Q : Matrix (Fin 2) (Fin 2) F) (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (r c : Fin 2) :
    ((P.map MvPolynomial.C * A * Q.map MvPolynomial.C :
        Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) F)) r c).IsHomogeneous 1 := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ 1 fun k _ => ?_
  rw [Finset.sum_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ 1 fun l _ => ?_
  rw [mul_right_comm, ← map_mul]
  exact (hA l k).C_mul _

private lemma m2Restrict_gl_step {F : Type*} [Field F]
    (X Xinv Y Yinv Z Zinv : Matrix (Fin 2) (Fin 2) F)
    (hX1 : X * Xinv = 1) (hX2 : Xinv * X = 1)
    (hY1 : Y * Yinv = 1) (hY2 : Yinv * Y = 1)
    (hZ1 : Z * Zinv = 1) (hZ2 : Zinv * Z = 1)
    (U V : Matrix (Fin 2) (Fin 2) F) (hUV : U ≠ 0 ∨ V ≠ 0) :
    ∀ k, (∃ S : CircuitSeq F (Fin 7) k, S.computes (m2Restrict F (matPairPoly U V))) →
      ∃ S' : CircuitSeq F (Fin 7) k,
        S'.computes (m2Restrict F (matPairPoly (Y * U * X) (Z * V * Yinv))) := by
  let φ := glActAlgEquiv Xinv X Yinv Y Zinv Z hX2 hX1 hY2 hY1 hZ2 hZ1
  have hA_hom : ∀ i j : Fin 2, ((varMatA F) i j).IsHomogeneous 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> exact MvPolynomial.isHomogeneous_X F _
  have hB_hom : ∀ i j : Fin 2, ((varMatB F) i j).IsHomogeneous 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> exact MvPolynomial.isHomogeneous_X F _
  have hφ_hom : ∀ v : Fin 8, (φ.symm (MvPolynomial.X v)).IsHomogeneous 1 := by
    intro v
    rw [glActAlgEquiv_symm_apply]
    fin_cases v
    · simpa [glActHom, varMatA] using isHomogeneous_mul_C_mat X Y (varMatA F) hA_hom 0 0
    · simpa [glActHom, varMatA] using isHomogeneous_mul_C_mat X Y (varMatA F) hA_hom 0 1
    · simpa [glActHom, varMatA] using isHomogeneous_mul_C_mat X Y (varMatA F) hA_hom 1 0
    · simpa [glActHom, varMatA] using isHomogeneous_mul_C_mat X Y (varMatA F) hA_hom 1 1
    · simpa [glActHom, varMatB] using isHomogeneous_mul_C_mat Yinv Z (varMatB F) hB_hom 0 0
    · simpa [glActHom, varMatB] using isHomogeneous_mul_C_mat Yinv Z (varMatB F) hB_hom 0 1
    · simpa [glActHom, varMatB] using isHomogeneous_mul_C_mat Yinv Z (varMatB F) hB_hom 1 0
    · simpa [glActHom, varMatB] using isHomogeneous_mul_C_mat Yinv Z (varMatB F) hB_hom 1 1
  have hφ_m2 : ∀ g ∈ m2Polys F, φ g ∈ Submodule.span F {x | x ∈ m2Polys F} := by
    intro g hg
    rw [glActAlgEquiv_apply]
    exact glActHom_m2Polys Xinv Yinv Y Zinv hY2 g hg
  have hℓ_ne : matPairPoly U V ≠ 0 := by
    intro h0
    rw [matPairPoly_eq_zero_iff] at h0
    rcases hUV with hU | hV
    · exact hU h0.1
    · exact hV h0.2
  have hsymm : φ.symm (matPairPoly U V) = matPairPoly (Y * U * X) (Z * V * Yinv) := by
    rw [glActAlgEquiv_symm_apply]
    exact glActHom_matPairPoly X Y Yinv Z U V
  intro k hk
  have htr := m2Restrict_transport φ hφ_hom hφ_m2 (matPairPoly_isHomogeneous U V) hℓ_ne k hk
  rwa [hsymm] at htr

private lemma m2Restrict_transpose_step {F : Type*} [Field F]
    (U V : Matrix (Fin 2) (Fin 2) F) (hUV : U ≠ 0 ∨ V ≠ 0) :
    ∀ k, (∃ S : CircuitSeq F (Fin 7) k, S.computes (m2Restrict F (matPairPoly U V))) →
      ∃ S' : CircuitSeq F (Fin 7) k, S'.computes (m2Restrict F (matPairPoly Vᵀ Uᵀ)) := by
  let φ := transposeAlgEquiv F
  have hφ_hom : ∀ v : Fin 8, (φ.symm (MvPolynomial.X v)).IsHomogeneous 1 := by
    intro v
    change (MvPolynomial.rename _ (MvPolynomial.X v)).IsHomogeneous 1
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.isHomogeneous_X F _
  have hℓ_ne : matPairPoly U V ≠ 0 := by
    intro h0
    rw [matPairPoly_eq_zero_iff] at h0
    rcases hUV with hU | hV
    · exact hU h0.1
    · exact hV h0.2
  intro k hk
  have htr := m2Restrict_transport φ hφ_hom transposeAlgEquiv_m2Polys
    (matPairPoly_isHomogeneous U V) hℓ_ne k hk
  rwa [transposeAlgEquiv_matPairPoly] at htr

private lemma exists_gl2_col0_e1 {F : Type*} [Field F] (v : Fin 2 → F) (hv : v ≠ 0) :
    ∃ (Z Zinv : Matrix (Fin 2) (Fin 2) F),
      Z * Zinv = 1 ∧ Zinv * Z = 1 ∧ (Z * Matrix.replicateCol Unit v) 0 () = 1 ∧
      (Z * Matrix.replicateCol Unit v) 1 () = 0 := by
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨!![(v 0)⁻¹, 0; -v 1 * (v 0)⁻¹, 1], !![v 0, 0; v 1, 1], ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv0]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv0]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hv0]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hv0]
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨!![0, (v 1)⁻¹; 1, 0], !![0, 1; v 1, 0], ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv1]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hv0, hv1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hv0]

private lemma exists_gl2_rank1_E11 {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) (hM : M ≠ 0) (hdet : M.det = 0) :
    ∃ (P Pinv Q Qinv : Matrix (Fin 2) (Fin 2) F),
      P * Pinv = 1 ∧ Pinv * P = 1 ∧ Q * Qinv = 1 ∧ Qinv * Q = 1 ∧
      P * M * Q = !![1, 0; 0, 0] := by
  classical
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  by_cases hc0 : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0
  · let v : Fin 2 → F := fun i => M i 0
    have hv : v ≠ 0 := fun h => by
      rcases hc0 with h0 | h1
      · exact h0 (congrFun h 0)
      · exact h1 (congrFun h 1)
    obtain ⟨P, Pinv, hP1, hP2, hPv0, hPv1⟩ := exists_gl2_col0_e1 v hv
    let α : F := if M 0 0 ≠ 0 then M 0 1 / M 0 0 else M 1 1 / M 1 0
    have hcol1 : ∀ i : Fin 2, M i 1 = α * M i 0 := by
      intro i
      by_cases h00 : M 0 0 ≠ 0
      · fin_cases i
        · simp [α, h00]
        · have hα : α = M 0 1 / M 0 0 := by simp [α, h00]
          change M 1 1 = α * M 1 0
          rw [hα, div_mul_eq_mul_div, eq_div_iff h00]
          linear_combination hdet'
      · push Not at h00
        have h10 : M 1 0 ≠ 0 := hc0.resolve_left (by simp [h00])
        have h01 : M 0 1 = 0 := by
          have : M 0 1 * M 1 0 = 0 := by linear_combination -hdet' + h00 * M 1 1
          exact (mul_eq_zero.mp this).resolve_right h10
        fin_cases i
        · simp [h00, h01]
        · simp [α, h00, h10]
    refine ⟨P, Pinv, !![1, -α; 0, 1], !![1, α; 0, 1], hP1, hP2, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, v] using hPv0
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hcol1 0, hcol1 1]; ring
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, v] using hPv1
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hcol1 0, hcol1 1]; ring
  · push Not at hc0
    let S : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]
    have hS : S * S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    let v : Fin 2 → F := fun i => M i 1
    have hv : v ≠ 0 := by
      intro hv0
      apply hM
      ext i j; fin_cases i <;> fin_cases j
      · exact hc0.1
      · exact congrFun hv0 0
      · exact hc0.2
      · exact congrFun hv0 1
    obtain ⟨P, Pinv, hP1, hP2, hPv0, hPv1⟩ := exists_gl2_col0_e1 v hv
    refine ⟨P, Pinv, S, S, hP1, hP2, hS, hS, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [S, Matrix.mul_apply, Fin.sum_univ_two, v] using hPv0
    · simp [S, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
    · simpa [S, Matrix.mul_apply, Fin.sum_univ_two, v] using hPv1
    · simp [S, Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]

private lemma m2Restrict_gl_case_unitU {F : Type*} [Field F]
    (U V : Matrix (Fin 2) (Fin 2) F) (hU : IsUnit U.det) :
    ∃ orb : M2Orbit, ∀ k,
      (∃ S : CircuitSeq F (Fin 7) k, S.computes (m2Restrict F (matPairPoly U V))) →
      ∃ S' : CircuitSeq F (Fin 7) k, S'.computes (orbitPolys F orb) := by
  have hU1 : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hU2 : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hUV : U ≠ 0 ∨ V ≠ 0 := Or.inl fun h0 => by simp [h0] at hU
  let V₁ := V * U
  by_cases hV0 : V₁ = 0
  · refine ⟨.orbit2, fun k hk => ?_⟩
    have htr := m2Restrict_gl_step 1 1 U⁻¹ U 1 1
      (mul_one 1) (mul_one 1) hU1 hU2 (mul_one 1) (mul_one 1) U V hUV k hk
    rw [hU1, Matrix.mul_one, one_mul] at htr
    change ∃ S' : CircuitSeq F (Fin 7) k, S'.computes (m2Restrict F (matPairPoly 1 V₁)) at htr
    rw [hV0, ← matPairPoly_canonHyperplane (F := F) .orbit2, m2Restrict_canonHyperplane] at htr
    exact htr
  · by_cases hVdet : IsUnit V₁.det
    · have hV1 : V₁⁻¹ * V₁ = 1 := Matrix.nonsing_inv_mul V₁ hVdet
      have hV2 : V₁ * V₁⁻¹ = 1 := Matrix.mul_nonsing_inv V₁ hVdet
      refine ⟨.orbit5, fun k hk => ?_⟩
      have h1 := m2Restrict_gl_step 1 1 U⁻¹ U 1 1
        (mul_one 1) (mul_one 1) hU1 hU2 (mul_one 1) (mul_one 1) U V hUV k hk
      rw [hU1, Matrix.mul_one, one_mul] at h1
      have h2 := m2Restrict_gl_step 1 1 1 1 V₁⁻¹ V₁
        (mul_one 1) (mul_one 1) (mul_one 1) (mul_one 1) hV1 hV2 1 V₁ (Or.inl one_ne_zero) k h1
      rw [one_mul, Matrix.mul_one, hV1, Matrix.mul_one] at h2
      rw [← matPairPoly_canonHyperplane (F := F) .orbit5, m2Restrict_canonHyperplane] at h2
      exact h2
    · have hVdet0 : V₁.det = 0 := by simpa [isUnit_iff_ne_zero] using hVdet
      obtain ⟨P, Pinv, Q, Qinv, hP1, hP2, hQ1, hQ2, hPMQ⟩ :=
        exists_gl2_rank1_E11 V₁ hV0 hVdet0
      refine ⟨.orbit4, fun k hk => ?_⟩
      have h1 := m2Restrict_gl_step 1 1 U⁻¹ U 1 1
        (mul_one 1) (mul_one 1) hU1 hU2 (mul_one 1) (mul_one 1) U V hUV k hk
      rw [hU1, Matrix.mul_one, one_mul] at h1
      have h2 := m2Restrict_gl_step Q Qinv Qinv Q P Pinv hQ1 hQ2 hQ2 hQ1 hP1 hP2
        1 V₁ (Or.inl one_ne_zero) k h1
      rw [Matrix.mul_one, hQ2, hPMQ] at h2
      rw [← matPairPoly_canonHyperplane (F := F) .orbit4, m2Restrict_canonHyperplane] at h2
      exact h2

/-- **6-Orbit Classification (`m2_hyperplane_six_orbits`):**
    Under `GL_2(F)^3 ⋊ ℤ_2`, every nonzero linear hyperplane `ℓ(A, B) = tr(U A + V B) ≠ 0`
    over EVERY field `F` reduces product-count-preservingly to one of the 6 canonical `M2Orbit`s. -/
theorem m2_hyperplane_six_orbits :
    ∀ (F : Type*) [Field F] (ℓ : MvPolynomial (Fin 8) F),
      ℓ.IsHomogeneous 1 → ℓ ≠ 0 →
      ∃ orb : M2Orbit, ∀ k,
        (∃ S : CircuitSeq F (Fin 7) k, S.computes (m2Restrict F ℓ)) →
        ∃ S' : CircuitSeq F (Fin 7) k, S'.computes (orbitPolys F orb) := by
  intro F _ ℓ hhom hℓ
  classical
  obtain ⟨U, V, rfl⟩ := exists_matPairPoly_of_isHomogeneous_one hhom
  have hUV : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hℓ
    rw [matPairPoly_eq_zero_iff]
    exact hnone
  by_cases hU : IsUnit U.det
  · exact m2Restrict_gl_case_unitU U V hU
  · by_cases hV : IsUnit V.det
    · have hVt : IsUnit Vᵀ.det := by simpa [Matrix.det_transpose] using hV
      obtain ⟨orb, horb⟩ := m2Restrict_gl_case_unitU Vᵀ Uᵀ hVt
      exact ⟨orb, fun k hk => horb k (m2Restrict_transpose_step U V hUV k hk)⟩
    · have hUdet0 : U.det = 0 := by simpa [isUnit_iff_ne_zero] using hU
      have hVdet0 : V.det = 0 := by simpa [isUnit_iff_ne_zero] using hV
      -- Ensure first matrix is nonzero using transpose involution if needed
      suffices hmain : ∀ (U₀ V₀ : Matrix (Fin 2) (Fin 2) F),
          U₀ ≠ 0 → U₀.det = 0 → V₀.det = 0 →
          ∃ orb : M2Orbit, ∀ k,
            (∃ S : CircuitSeq F (Fin 7) k, S.computes (m2Restrict F (matPairPoly U₀ V₀))) →
            ∃ S' : CircuitSeq F (Fin 7) k, S'.computes (orbitPolys F orb) by
        by_cases hU0 : U = 0
        · have hV0 : V ≠ 0 := hUV.resolve_left (not_not.mpr hU0)
          have hVt0 : Vᵀ ≠ 0 := fun ht => hV0 (by simpa using congrArg Matrix.transpose ht)
          obtain ⟨orb, horb⟩ := hmain Vᵀ Uᵀ hVt0 (by simpa [Matrix.det_transpose] using hVdet0)
            (by simpa [Matrix.det_transpose] using hUdet0)
          exact ⟨orb, fun k hk => horb k (m2Restrict_transpose_step U V hUV k hk)⟩
        · exact hmain U V hU0 hUdet0 hVdet0
      intro U₀ V₀ hU0 hU₀det hV₀det
      obtain ⟨P₀, P₀inv, Q₀, Q₀inv, hP₀1, hP₀2, hQ₀1, hQ₀2, hPUQ⟩ :=
        exists_gl2_rank1_E11 U₀ hU0 hU₀det
      let E₁₁ : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 0]
      let V₁ := V₀ * P₀inv
      have hV₁det : V₁.det = 0 := by simp [V₁, Matrix.det_mul, hV₀det]
      have hstep1 : ∀ k, (∃ S : CircuitSeq F (Fin 7) k, S.computes (m2Restrict F (matPairPoly U₀ V₀))) →
          ∃ S' : CircuitSeq F (Fin 7) k, S'.computes (m2Restrict F (matPairPoly E₁₁ V₁)) := by
        intro k hk
        have htr := m2Restrict_gl_step Q₀ Q₀inv P₀ P₀inv 1 1 hQ₀1 hQ₀2 hP₀1 hP₀2
          (mul_one 1) (mul_one 1) U₀ V₀ (Or.inl hU0) k hk
        rw [hPUQ, one_mul] at htr
        exact htr
      by_cases hV₁ : V₁ = 0
      · let S : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]
        have hS : S * S = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
        have hSES : S * E₁₁ * S = !![0, 0; 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S, E₁₁, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨.orbit1, fun k hk => ?_⟩
        have h2 := m2Restrict_gl_step S S S S 1 1 hS hS hS hS (mul_one 1) (mul_one 1)
          E₁₁ V₁ (Or.inl (by intro h; have := congrArg (fun M => M 0 0) h; simp [E₁₁] at this)) k (hstep1 k hk)
        rw [hSES, hV₁, Matrix.mul_zero, Matrix.zero_mul, ← matPairPoly_canonHyperplane (F := F) .orbit1,
          m2Restrict_canonHyperplane] at h2
        exact h2
      · have hE₁₁_ne : E₁₁ ≠ 0 := by
          intro h; have := congrArg (fun M => M 0 0) h; simp [E₁₁] at this
        by_cases hc0 : V₁ 0 0 ≠ 0 ∨ V₁ 1 0 ≠ 0
        · let v₀ : Fin 2 → F := fun i => V₁ i 0
          have hv₀ : v₀ ≠ 0 := fun h => by
            rcases hc0 with h0 | h1
            · exact h0 (congrFun h 0)
            · exact h1 (congrFun h 1)
          obtain ⟨Z, Zinv, hZ1, hZ2, hZv0, hZv1⟩ := exists_gl2_col0_e1 v₀ hv₀
          have hdet1 : V₁ 0 0 * V₁ 1 1 - V₁ 0 1 * V₁ 1 0 = 0 := by
            simpa [Matrix.det_fin_two] using hV₁det
          let α : F := if V₁ 0 0 ≠ 0 then V₁ 0 1 / V₁ 0 0 else V₁ 1 1 / V₁ 1 0
          have hcol1 : ∀ i : Fin 2, V₁ i 1 = α * V₁ i 0 := by
            intro i
            by_cases h00 : V₁ 0 0 ≠ 0
            · fin_cases i
              · simp [α, h00]
              · have hα : α = V₁ 0 1 / V₁ 0 0 := by simp [α, h00]
                change V₁ 1 1 = α * V₁ 1 0
                rw [hα, div_mul_eq_mul_div, eq_div_iff h00]
                linear_combination hdet1
            · push Not at h00
              have h10 : V₁ 1 0 ≠ 0 := hc0.resolve_left (by simp [h00])
              have h01 : V₁ 0 1 = 0 := by
                have : V₁ 0 1 * V₁ 1 0 = 0 := by linear_combination -hdet1 + h00 * V₁ 1 1
                exact (mul_eq_zero.mp this).resolve_right h10
              fin_cases i
              · simp [h00, h01]
              · simp [α, h00, h10]
          let Y₁ : Matrix (Fin 2) (Fin 2) F := !![1, α; 0, 1]
          let Y₁inv : Matrix (Fin 2) (Fin 2) F := !![1, -α; 0, 1]
          have hY1 : Y₁ * Y₁inv = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, Y₁inv, Matrix.mul_apply, Fin.sum_univ_two]
          have hY2 : Y₁inv * Y₁ = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, Y₁inv, Matrix.mul_apply, Fin.sum_univ_two]
          have hYE : Y₁ * E₁₁ * 1 = E₁₁ := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, E₁₁, Matrix.mul_apply, Fin.sum_univ_two]
          have hZVY : Z * V₁ * Y₁inv = E₁₁ := by
            ext i j; fin_cases i <;> fin_cases j
            · simpa [E₁₁, Y₁inv, Matrix.mul_apply, Fin.sum_univ_two, v₀] using hZv0
            · simp [E₁₁, Y₁inv, Matrix.mul_apply, Fin.sum_univ_two, hcol1 0, hcol1 1]; ring
            · simpa [E₁₁, Y₁inv, Matrix.mul_apply, Fin.sum_univ_two, v₀] using hZv1
            · simp [E₁₁, Y₁inv, Matrix.mul_apply, Fin.sum_univ_two, hcol1 0, hcol1 1]; ring
          refine ⟨.orbit3b, fun k hk => ?_⟩
          have h2 := m2Restrict_gl_step 1 1 Y₁ Y₁inv Z Zinv (mul_one 1) (mul_one 1)
            hY1 hY2 hZ1 hZ2 E₁₁ V₁ (Or.inl hE₁₁_ne) k (hstep1 k hk)
          rw [hYE, hZVY, ← matPairPoly_canonHyperplane (F := F) .orbit3b, m2Restrict_canonHyperplane] at h2
          exact h2
        · push Not at hc0
          let v₁ : Fin 2 → F := fun i => V₁ i 1
          have hv₁ : v₁ ≠ 0 := by
            intro hv
            apply hV₁
            ext i j; fin_cases i <;> fin_cases j
            · exact hc0.1
            · exact congrFun hv 0
            · exact hc0.2
            · exact congrFun hv 1
          obtain ⟨Z₀, Z₀inv, hZ₀1, hZ₀2, hZv0, hZv1⟩ := exists_gl2_col0_e1 v₁ hv₁
          let S : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]
          have hS : S * S = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
          let Z := S * Z₀
          let Zinv := Z₀inv * S
          have hZ1 : Z * Zinv = 1 := by
            dsimp only [Z, Zinv]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z₀, hZ₀1, one_mul, hS]
          have hZ2 : Zinv * Z = 1 := by
            dsimp only [Z, Zinv]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hS, one_mul, hZ₀2]
          have hZV : Z * V₁ * 1 = !![0, 0; 0, 1] := by
            rw [Matrix.mul_one]
            dsimp only [Z]
            rw [Matrix.mul_assoc]
            have hZ0V : Z₀ * V₁ = !![0, 1; 0, 0] := by
              ext i j; fin_cases i <;> fin_cases j
              · simp [Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
              · simpa [Matrix.mul_apply, Fin.sum_univ_two, v₁] using hZv0
              · simp [Matrix.mul_apply, Fin.sum_univ_two, hc0.1, hc0.2]
              · simpa [Matrix.mul_apply, Fin.sum_univ_two, v₁] using hZv1
            rw [hZ0V]
            ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
          refine ⟨.orbit3a, fun k hk => ?_⟩
          have h2 := m2Restrict_gl_step 1 1 1 1 Z Zinv (mul_one 1) (mul_one 1)
            (mul_one 1) (mul_one 1) hZ1 hZ2 E₁₁ V₁ (Or.inl hE₁₁_ne) k (hstep1 k hk)
          rw [one_mul, Matrix.mul_one, hZV, ← matPairPoly_canonHyperplane (F := F) .orbit3a,
            m2Restrict_canonHyperplane] at h2
          exact h2

end SixOrbits

