import UnboundedFanInM2.M2QuadraticRank
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Module 6: Polynomial `psiHom` Substitution & Arbitrary-Depth `Lemma E.13` (`char(F) ≠ 2`)

Accompanying `arXiv:2611.23622v1` (*Partial Homogenization and the Structure of Optimal Algebraic Algorithms*,
Appendix E, `Lemma E.13` & `Corollary E.14`):
1. `totalDegree_mul_eq` and `homogeneousComponent_top_mul` over any `[Field F]`.
2. `direct_psi_factor_uniqueness`: polynomial-only `z ↦ t·π(z) + u·v_1` factor-shift uniqueness via `Polynomial.roots`
   (replacing characteristic-0 formal power-series logarithms and integer divisions).
3. `hessian2_rank_le_of_in_span_linear`: `rank (hessian2 q) ≤ 3` for quadratic forms in the span of ≤3 linear products.
4. `lemma_e13_arbitrary_depth` & `orbit_e13_c_infty_ge_six`: `6 ≤ C.productCount` on Orbits `2, 3b, 4, 5`
   at arbitrary depth over EVERY field `F` with `(2 : F) ≠ 0`.
-/

open scoped BigOperators

namespace UnboundedFanInM2

open Matrix Submodule Module

/-! ## Section 1: Total-Degree Additivity & Leading Homogeneous Component -/

section TotalDegreeTopComponent

theorem totalDegree_mul_eq {F V : Type*} [Field F]
    {f g : MvPolynomial V F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree :=
  MvPolynomial.totalDegree_mul_of_isDomain hf hg

lemma totalDegree_finset_prod_eq {F V ι : Type*} [Field F]
    (s : Finset ι) (f : ι → MvPolynomial V F) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, totalDegree_mul_eq hfa hprod_ne, ih hfs]

theorem homogeneousComponent_top_ne_zero {F V : Type*} [CommRing F] [Nontrivial F]
    {f : MvPolynomial V F} (hf : f ≠ 0) :
    MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
  classical
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨d, hd, hsup⟩ :=
    Finset.exists_mem_eq_sup f.support hne (fun m : V →₀ ℕ => (Finsupp.toMultiset m).card)
  have hdeg : d.degree = f.totalDegree := by
    rw [MvPolynomial.totalDegree_eq, hsup, Finsupp.card_toMultiset, Finsupp.degree_eq_weight_one,
      Finsupp.weight_apply]
    simp only [smul_eq_mul, mul_one]
    rfl
  intro hzero
  have hc := congrArg (fun p : MvPolynomial V F => p.coeff d) hzero
  rw [MvPolynomial.coeff_homogeneousComponent, hdeg, ite_eq_left_iff.mpr (fun hne_d => absurd rfl hne_d),
    AddMonoidAlgebra.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hd) hc

theorem homogeneousComponent_top_mul {F V : Type*} [CommRing F]
    (f g : MvPolynomial V F) :
    MvPolynomial.homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) =
      MvPolynomial.homogeneousComponent f.totalDegree f *
        MvPolynomial.homogeneousComponent g.totalDegree g := by
  classical
  conv_lhs =>
    arg 2
    rw [← MvPolynomial.sum_homogeneousComponent f, ← MvPolynomial.sum_homogeneousComponent g]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [map_sum]
  rw [Finset.sum_eq_single f.totalDegree]
  · rw [Finset.sum_eq_single g.totalDegree]
    · apply MvPolynomial.homogeneousComponent_eq_self
      exact (MvPolynomial.homogeneousComponent_isHomogeneous _ _).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
    · intro j hj hne
      have hjle : j ≤ g.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjlt : j < g.totalDegree := lt_of_le_of_ne hjle hne
      apply MvPolynomial.homogeneousComponent_eq_zero
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous f.totalDegree f).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j g)
      exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
    · intro hg_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self g.totalDegree)) hg_mem
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    have hile : i ≤ f.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hilt : i < f.totalDegree := lt_of_le_of_ne hile hne
    have hjle : j ≤ g.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    apply MvPolynomial.homogeneousComponent_eq_zero
    have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j g)
    exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
  · intro hf_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self f.totalDegree)) hf_mem

lemma homogeneousComponent_top_finset_prod {F V ι : Type*} [Field F]
    (s : Finset ι) (f : ι → MvPolynomial V F) (hf : ∀ i ∈ s, f i ≠ 0) :
    MvPolynomial.homogeneousComponent (∑ i ∈ s, (f i).totalDegree) (∏ i ∈ s, f i) =
      ∏ i ∈ s, MvPolynomial.homogeneousComponent (f i).totalDegree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      ← totalDegree_finset_prod_eq s f hfs, homogeneousComponent_top_mul,
      totalDegree_finset_prod_eq s f hfs, ih hfs]

end TotalDegreeTopComponent

/-! ## Section 2: Direct Polynomial-Only `ψ`-Substitution Factor Uniqueness -/

section DirectPsiFactorUniqueness

private lemma exists_coeff_single_ne_zero_of_isHomogeneous_one {F V : Type*} [CommRing F]
    {ℓ : MvPolynomial V F} (hℓ : ℓ.IsHomogeneous 1) (hℓ0 : ℓ ≠ 0) :
    ∃ a : V, ℓ.coeff (Finsupp.single a 1) ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hℓ0
  have hdeg : d.sum (fun _ k => k) = 1 := by
    simpa [Finsupp.weight_apply] using hℓ (MvPolynomial.mem_support_iff.mp hd)
  have hds : d.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : d = 0 := Finsupp.support_eq_empty.mp hne
    subst h0
    simp at hdeg
  obtain ⟨a, ha⟩ := hds
  have ha_pos : 0 < d a := (Finsupp.mem_support_iff.mp ha).bot_lt
  have ha_le : d a ≤ 1 := by
    rw [← hdeg]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
  have ha_eq : d a = 1 := by omega
  have hother : ∀ b : V, b ≠ a → d b = 0 := by
    intro b hba
    by_contra hb0
    have hb_mem : b ∈ d.support := Finsupp.mem_support_iff.mpr hb0
    have hle : d a + d b ≤ d.sum (fun _ k => k) := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ ha,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, hb_mem⟩)]
      omega
    omega
  have hd_single : d = Finsupp.single a 1 := by
    ext b
    by_cases hba : b = a
    · subst hba; simp [ha_eq]
    · rw [hother b hba, Finsupp.single_eq_of_ne hba]
  exact ⟨a, hd_single ▸ MvPolynomial.mem_support_iff.mp hd⟩

private lemma isHomogeneous_one_eq_sum_single {F V : Type*} [CommRing F]
    {ℓ : MvPolynomial V F} (hℓ : ℓ.IsHomogeneous 1) :
    ∃ s : Finset V, ℓ = ∑ a ∈ s, MvPolynomial.C (ℓ.coeff (Finsupp.single a 1)) * MvPolynomial.X a := by
  classical
  have hmem : ∀ d ∈ ℓ.support, ∃ a : V, d = Finsupp.single a 1 := by
    intro d hd
    have hdeg : d.sum (fun _ k => k) = 1 := by
      simpa [Finsupp.weight_apply] using hℓ (MvPolynomial.mem_support_iff.mp hd)
    have hds : d.support.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : d = 0 := Finsupp.support_eq_empty.mp hne
      subst h0
      simp at hdeg
    obtain ⟨a, ha⟩ := hds
    have ha_pos : 0 < d a := (Finsupp.mem_support_iff.mp ha).bot_lt
    have ha_le : d a ≤ 1 := hdeg ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
    have ha_eq : d a = 1 := by omega
    have hd_single : d = Finsupp.single a 1 := by
      ext b
      by_cases hba : b = a
      · subst hba; simp [ha_eq]
      · have hb0 : d b = 0 := by
          by_contra hbne
          have hbm : b ∈ d.support := Finsupp.mem_support_iff.mpr hbne
          have hle : d a + d b ≤ d.sum (fun _ k => k) := by
            rw [Finsupp.sum, ← Finset.add_sum_erase _ _ ha,
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, hbm⟩)]
            omega
          omega
        rw [hb0, Finsupp.single_eq_of_ne hba]
    exact ⟨a, hd_single⟩
  refine ⟨ℓ.support.biUnion fun d => d.support, ?_⟩
  conv_lhs => rw [ℓ.as_sum]
  have hsup_single : ∀ a : V, (Finsupp.single a 1 : V →₀ ℕ).support = {a} := by
    intro a; ext b; simp
  have hsub : ∀ d ∈ ℓ.support,
      MvPolynomial.monomial d (ℓ.coeff d) =
        ∑ a ∈ d.support, MvPolynomial.C (ℓ.coeff (Finsupp.single a 1)) * MvPolynomial.X a := by
    intro d hd
    obtain ⟨a, rfl⟩ := hmem d hd
    rw [hsup_single a, Finset.sum_singleton, MvPolynomial.C_mul_X_eq_monomial]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_biUnion]
  intro d₁ hd₁ d₂ hd₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  obtain ⟨a₁, rfl⟩ := hmem d₁ hd₁
  obtain ⟨a₂, rfl⟩ := hmem d₂ hd₂
  rw [hsup_single a₁, Finset.mem_singleton] at ha₁
  rw [hsup_single a₂, Finset.mem_singleton] at ha₂
  exact hne (by subst ha₁; subst ha₂; rfl)

private lemma eval_single_vector_isHomogeneous_one {F V : Type*} [CommRing F]
    (v : V → F) {ℓ : MvPolynomial V F} (hℓ : ℓ.IsHomogeneous 1) :
    ∃ s : Finset V, ℓ = ∑ a ∈ s, MvPolynomial.C (ℓ.coeff (Finsupp.single a 1)) * MvPolynomial.X a ∧
      MvPolynomial.eval v ℓ = ∑ a ∈ s, ℓ.coeff (Finsupp.single a 1) * v a := by
  obtain ⟨s, hs⟩ := isHomogeneous_one_eq_sum_single hℓ
  refine ⟨s, hs, ?_⟩
  conv_lhs => rw [hs]
  simp [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private noncomputable def piHom {F V : Type*} [CommRing F]
    (v₁ : V → F) (l₀ : MvPolynomial V F) : MvPolynomial V F →ₐ[F] MvPolynomial V F :=
  MvPolynomial.aeval fun a => MvPolynomial.X a - MvPolynomial.C (v₁ a) * l₀

private lemma piHom_of_isHomogeneous_one {F V : Type*} [CommRing F]
    (v₁ : V → F) (l₀ ℓ : MvPolynomial V F) (hℓ : ℓ.IsHomogeneous 1) :
    piHom v₁ l₀ ℓ = ℓ - MvPolynomial.C (MvPolynomial.eval v₁ ℓ) * l₀ := by
  obtain ⟨s, hs, heval⟩ := eval_single_vector_isHomogeneous_one v₁ hℓ
  conv_lhs => rw [hs]
  simp only [piHom, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.aeval_X, mul_sub]
  rw [Finset.sum_sub_distrib, ← hs, heval, map_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, mul_assoc]

private lemma piHom_eq_zero_iff_dvd {F V : Type*} [Field F]
    {v₁ : V → F} {l₀ : MvPolynomial V F}
    (hl₀ : l₀.IsHomogeneous 1) (hv₁ : MvPolynomial.eval v₁ l₀ = 1)
    (p : MvPolynomial V F) :
    piHom v₁ l₀ p = 0 ↔ l₀ ∣ p := by
  have hpil₀ : piHom v₁ l₀ l₀ = 0 := by
    rw [piHom_of_isHomogeneous_one v₁ l₀ l₀ hl₀, hv₁, map_one, one_mul, sub_self]
  constructor
  · intro hp
    let I : Ideal (MvPolynomial V F) := Ideal.span {l₀}
    let q : MvPolynomial V F →ₐ[F] MvPolynomial V F ⧸ I := Ideal.Quotient.mkₐ F I
    have hq_comp : q.comp (piHom v₁ l₀) = q := by
      apply MvPolynomial.algHom_ext
      intro a
      simp only [AlgHom.coe_comp, Function.comp_apply, piHom, MvPolynomial.aeval_X,
        map_sub, map_mul]
      have hql₀ : q l₀ = 0 := by
        dsimp [q]
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton l₀)
      rw [hql₀, mul_zero, sub_zero]
    have hqp : q p = 0 := by
      rw [← hq_comp, AlgHom.coe_comp, Function.comp_apply, hp, map_zero]
    dsimp [q] at hqp
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hqp
    exact hqp
  · rintro ⟨g, rfl⟩
    rw [map_mul, hpil₀, zero_mul]

private noncomputable def psiHom {F V : Type*} [CommRing F]
    (v₁ : V → F) (l₀ : MvPolynomial V F) :
    MvPolynomial V F →ₐ[F] Polynomial (MvPolynomial (Option V) F) :=
  MvPolynomial.aeval fun a =>
    Polynomial.C (MvPolynomial.C (v₁ a) * MvPolynomial.X none) +
      Polynomial.C (MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.X a))) * Polynomial.X

private lemma psiHom_of_isHomogeneous_one {F V : Type*} [CommRing F]
    (v₁ : V → F) (l₀ ℓ : MvPolynomial V F) (hℓ : ℓ.IsHomogeneous 1) :
    psiHom v₁ l₀ ℓ =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval v₁ ℓ) * MvPolynomial.X none) +
        Polynomial.C (MvPolynomial.rename some (piHom v₁ l₀ ℓ)) * Polynomial.X := by
  obtain ⟨s, hs, heval⟩ := eval_single_vector_isHomogeneous_one v₁ hℓ
  have h1 : ∀ a : V, (psiHom v₁ l₀) (MvPolynomial.X a) =
      Polynomial.C (MvPolynomial.C (v₁ a) * MvPolynomial.X none) +
        Polynomial.C (MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.X a))) * Polynomial.X := by
    intro a; simp [psiHom]
  have hsum : psiHom v₁ l₀ ℓ =
      ∑ a ∈ s, (Polynomial.C (MvPolynomial.C (ℓ.coeff (Finsupp.single a 1) * v₁ a) * MvPolynomial.X none) +
        Polynomial.C (MvPolynomial.rename some (MvPolynomial.C (ℓ.coeff (Finsupp.single a 1)) *
          piHom v₁ l₀ (MvPolynomial.X a))) * Polynomial.X) := by
    conv_lhs => rw [hs]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, h1 a]
    have halg : algebraMap F (Polynomial (MvPolynomial (Option V) F)) (ℓ.coeff (Finsupp.single a 1)) =
        Polynomial.C (MvPolynomial.C (ℓ.coeff (Finsupp.single a 1))) := rfl
    rw [halg, mul_add, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul, map_mul,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.rename_C, mul_assoc]
  rw [hsum, Finset.sum_add_distrib]
  congr 1
  · rw [← map_sum Polynomial.C, ← Finset.sum_mul, ← map_sum, heval]
  · rw [← Finset.sum_mul, ← map_sum Polynomial.C, ← map_sum]
    congr 3
    symm
    calc
      piHom v₁ l₀ ℓ = piHom v₁ l₀ (∑ a ∈ s, MvPolynomial.C (ℓ.coeff (Finsupp.single a 1)) * MvPolynomial.X a) := by
        rw [← hs]
      _ = ∑ a ∈ s, MvPolynomial.C (ℓ.coeff (Finsupp.single a 1)) * piHom v₁ l₀ (MvPolynomial.X a) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, MvPolynomial.algebraMap_eq]

private lemma psiHom_natDegree_monomial_le {F V : Type*} [CommRing F]
    (v₁ : V → F) (l₀ : MvPolynomial V F) (d : V →₀ ℕ) (c : F) :
    (psiHom v₁ l₀ (MvPolynomial.monomial d c)).natDegree ≤ d.sum (fun _ e => e) ∧
      (psiHom v₁ l₀ (MvPolynomial.monomial d c)).coeff (d.sum fun _ e => e) =
        MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.monomial d c)) := by
  classical
  have hX : ∀ a : V, (psiHom v₁ l₀ (MvPolynomial.X a)).natDegree ≤ 1 ∧
      (psiHom v₁ l₀ (MvPolynomial.X a)).coeff 1 =
        MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.X a)) := by
    intro a
    simp only [psiHom, MvPolynomial.aeval_X]
    constructor
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
      · exact le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_X_le])
    · simp [Polynomial.coeff_mul_X]
  have hpow : ∀ (a : V) (e : ℕ), (psiHom v₁ l₀ (MvPolynomial.X a ^ e)).natDegree ≤ e ∧
      (psiHom v₁ l₀ (MvPolynomial.X a ^ e)).coeff e =
        MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.X a ^ e)) := by
    intro a e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, map_mul, map_mul, map_mul]
      constructor
      · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ih.1 (hX a).1)
      · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 (hX a).1, ih.2, (hX a).2]
  have hprod : (psiHom v₁ l₀ (d.prod fun a e => MvPolynomial.X a ^ e)).natDegree ≤
      d.sum (fun _ e => e) ∧
      (psiHom v₁ l₀ (d.prod fun a e => MvPolynomial.X a ^ e)).coeff (d.sum fun _ e => e) =
        MvPolynomial.rename some (piHom v₁ l₀ (d.prod fun a e => MvPolynomial.X a ^ e)) := by
    rw [Finsupp.prod, Finsupp.sum]
    induction d.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul, map_mul, map_mul]
      constructor
      · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hpow a (d a)).1 ih.1)
      · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hpow a (d a)).1 ih.1,
          (hpow a (d a)).2, ih.2]
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : psiHom v₁ l₀ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; rfl
  rw [hC]
  constructor
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hprod.1
  · rw [Polynomial.coeff_C_mul, hprod.2, map_mul, map_mul]
    conv_rhs =>
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, MvPolynomial.algebraMap_eq,
        MvPolynomial.rename_C]

private lemma psiHom_natDegree_le_and_coeff_top {F V : Type*} [CommRing F]
    (v₁ : V → F) (l₀ p : MvPolynomial V F) (k : ℕ) (hk : p.totalDegree ≤ k) :
    (psiHom v₁ l₀ p).natDegree ≤ k ∧
      (psiHom v₁ l₀ p).coeff k =
        MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.homogeneousComponent k p)) := by
  classical
  have hsum := p.as_sum
  have hdeg_le : ∀ d ∈ p.support, d.sum (fun _ e => e) ≤ k := fun d hd =>
    le_trans (Finset.le_sup (f := fun m : V →₀ ℕ => m.sum fun _ e => e) hd) hk
  constructor
  · conv_lhs => rw [hsum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    exact le_trans (psiHom_natDegree_monomial_le v₁ l₀ d (p.coeff d)).1 (hdeg_le d hd)
  · conv_lhs =>
      rw [hsum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
    conv_rhs => rw [hsum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdk := hdeg_le d hd
    rcases lt_or_eq_of_le hdk with hlt | heq
    · have h1 : (psiHom v₁ l₀ (MvPolynomial.monomial d (p.coeff d))).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        exact lt_of_le_of_lt (psiHom_natDegree_monomial_le v₁ l₀ d (p.coeff d)).1 hlt
      have h2 : MvPolynomial.homogeneousComponent k (MvPolynomial.monomial d (p.coeff d)) = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero
        exact lt_of_le_of_lt (MvPolynomial.totalDegree_monomial_le d (p.coeff d)) hlt
      rw [h1, h2, map_zero, map_zero]
    · rw [← heq, (psiHom_natDegree_monomial_le v₁ l₀ d (p.coeff d)).2]
      have hhom : MvPolynomial.homogeneousComponent (d.sum fun _ e => e)
          (MvPolynomial.monomial d (p.coeff d)) = MvPolynomial.monomial d (p.coeff d) :=
        MvPolynomial.homogeneousComponent_eq_self
          (MvPolynomial.isHomogeneous_monomial (d := d) (p.coeff d)
            (by simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]))
      rw [hhom]

/-- **Direct Polynomial-Only `ψ`-Substitution Factor Uniqueness** over EVERY `[Field F]`.
    If `P₁ - P₂` has `totalDegree ≤ 2` and `P_i = (∏ j : Fin m₀, (l₀ + C (a_i j))) * R_i` with
    `m₀ + 3 ≤ D`, `R_i.totalDegree ≤ D - m₀`, common top part `R₁^{[D-m₀]} = R₂^{[D-m₀]}`, and
    `¬ l₀ ∣ R₁^{[D-m₀]}`, then the translated factors `∏ j, (l₀ + C (a_i j))` coincide. -/
theorem direct_psi_factor_uniqueness {F V : Type*} [Field F]
    {P₁ P₂ l₀ R₁ R₂ : MvPolynomial V F} {m₀ D : ℕ}
    {a₁ a₂ : Fin m₀ → F}
    (hl₀ : l₀.IsHomogeneous 1) (hl₀0 : l₀ ≠ 0)
    (hdiff : (P₁ - P₂).totalDegree ≤ 2) (hmD : m₀ + 3 ≤ D)
    (hP₁ : P₁ = (∏ j : Fin m₀, (l₀ + MvPolynomial.C (a₁ j))) * R₁)
    (hP₂ : P₂ = (∏ j : Fin m₀, (l₀ + MvPolynomial.C (a₂ j))) * R₂)
    (hR₁deg : R₁.totalDegree ≤ D - m₀) (hR₂deg : R₂.totalDegree ≤ D - m₀)
    (hRtop : MvPolynomial.homogeneousComponent (D - m₀) R₁ =
      MvPolynomial.homogeneousComponent (D - m₀) R₂)
    (hndvd : ¬ l₀ ∣ MvPolynomial.homogeneousComponent (D - m₀) R₁) :
    (∏ j : Fin m₀, (l₀ + MvPolynomial.C (a₁ j))) =
      ∏ j : Fin m₀, (l₀ + MvPolynomial.C (a₂ j)) := by
  classical
  obtain ⟨i₀, hc₀⟩ := exists_coeff_single_ne_zero_of_isHomogeneous_one hl₀ hl₀0
  let v₁ : V → F := fun a => if a = i₀ then (l₀.coeff (Finsupp.single i₀ 1))⁻¹ else 0
  have hv₁ : MvPolynomial.eval v₁ l₀ = 1 := by
    obtain ⟨s, hs, heval⟩ := eval_single_vector_isHomogeneous_one v₁ hl₀
    rw [heval]
    by_cases hi₀ : i₀ ∈ s
    · rw [Finset.sum_eq_single i₀]
      · simp [v₁, mul_inv_cancel₀ hc₀]
      · intro b _ hbi
        simp [v₁, hbi]
      · intro hnot
        exact absurd hi₀ hnot
    · exfalso
      have h0 : l₀.coeff (Finsupp.single i₀ 1) = 0 := by
        conv_lhs => rw [hs]
        rw [MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro b hb
        have hbi : b ≠ i₀ := fun heq => hi₀ (heq ▸ hb)
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : (Finsupp.single b 1 : V →₀ ℕ) ≠ Finsupp.single i₀ 1 :=
          fun heq => hbi ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
        simp [hne]
      exact hc₀ h0
  have hpil₀ : piHom v₁ l₀ l₀ = 0 := by
    rw [piHom_of_isHomogeneous_one v₁ l₀ l₀ hl₀, hv₁, map_one, one_mul, sub_self]
  have hpsi_l₀ : psiHom v₁ l₀ l₀ = Polynomial.C (MvPolynomial.X none) := by
    rw [psiHom_of_isHomogeneous_one v₁ l₀ l₀ hl₀, hv₁, hpil₀, map_zero, map_one, one_mul,
      Polynomial.C_0, zero_mul, add_zero]
  have hpsi_lin : ∀ c : F, psiHom v₁ l₀ (l₀ + MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.X none + MvPolynomial.C c) := by
    intro c
    have hCc : psiHom v₁ l₀ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; rfl
    rw [map_add, hpsi_l₀, hCc, Polynomial.C_add]
  have hpsi_prod : ∀ a : Fin m₀ → F,
      psiHom v₁ l₀ (∏ j : Fin m₀, (l₀ + MvPolynomial.C (a j))) =
        Polynomial.C (∏ j : Fin m₀, (MvPolynomial.X none + MvPolynomial.C (a j))) := by
    intro a
    rw [map_prod]
    simp_rw [hpsi_lin]
    exact (map_prod (Polynomial.C : MvPolynomial (Option V) F →+* Polynomial (MvPolynomial (Option V) F))
      (fun j => MvPolynomial.X none + MvPolynomial.C (a j)) Finset.univ).symm
  have hdiff_coeff : (psiHom v₁ l₀ (P₁ - P₂)).coeff (D - m₀) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg := (psiHom_natDegree_le_and_coeff_top v₁ l₀ (P₁ - P₂) 2 hdiff).1
    omega
  rw [map_sub, Polynomial.coeff_sub, sub_eq_zero] at hdiff_coeff
  have hcoeff_P : ∀ (a : Fin m₀ → F) (R : MvPolynomial V F) (_ : R.totalDegree ≤ D - m₀),
      (psiHom v₁ l₀ ((∏ j : Fin m₀, (l₀ + MvPolynomial.C (a j))) * R)).coeff (D - m₀) =
        (∏ j : Fin m₀, (MvPolynomial.X none + MvPolynomial.C (a j))) *
          MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.homogeneousComponent (D - m₀) R)) := by
    intro a R hR
    rw [map_mul, hpsi_prod a, Polynomial.coeff_C_mul,
      (psiHom_natDegree_le_and_coeff_top v₁ l₀ R (D - m₀) hR).2]
  rw [hP₁, hP₂, hcoeff_P a₁ R₁ hR₁deg, hcoeff_P a₂ R₂ hR₂deg, hRtop] at hdiff_coeff
  let C₀ : MvPolynomial (Option V) F :=
    MvPolynomial.rename some (piHom v₁ l₀ (MvPolynomial.homogeneousComponent (D - m₀) R₂))
  have hC₀_ne : C₀ ≠ 0 := by
    dsimp [C₀]
    intro h0
    have hinj := MvPolynomial.rename_injective (R := F) some (@Option.some_injective V)
    have hpi0 : piHom v₁ l₀ (MvPolynomial.homogeneousComponent (D - m₀) R₂) = 0 :=
      hinj (h0.trans (map_zero _).symm)
    rw [← hRtop, piHom_eq_zero_iff_dvd hl₀ hv₁] at hpi0
    exact hndvd hpi0
  have heq_opt :
      (∏ j : Fin m₀, (MvPolynomial.X none + MvPolynomial.C (a₁ j) : MvPolynomial (Option V) F)) =
        ∏ j : Fin m₀, (MvPolynomial.X none + MvPolynomial.C (a₂ j)) :=
    mul_right_cancel₀ hC₀_ne hdiff_coeff
  let ev0 : MvPolynomial (Option V) F →ₐ[F] Polynomial F :=
    MvPolynomial.aeval fun x => match x with | none => Polynomial.X | some _ => 0
  have hev0 := congrArg ev0 heq_opt
  have hev_prod : ∀ a : Fin m₀ → F,
      ev0 (∏ j : Fin m₀, (MvPolynomial.X none + MvPolynomial.C (a j) : MvPolynomial (Option V) F)) =
        ∏ j : Fin m₀, (Polynomial.X + Polynomial.C (a j)) := by
    intro a
    rw [map_prod]
    congr 1
    ext j
    simp [ev0, Polynomial.algebraMap_eq]
  rw [hev_prod a₁, hev_prod a₂] at hev0
  have hroots := congrArg Polynomial.roots hev0
  have hprod_ne : ∀ a : Fin m₀ → F, (∏ j : Fin m₀, (Polynomial.X + Polynomial.C (a j) : Polynomial F)) ≠ 0 := by
    intro a
    rw [Finset.prod_ne_zero_iff]
    intro j _
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-a j)
  rw [Polynomial.roots_prod _ _ (hprod_ne a₁), Polynomial.roots_prod _ _ (hprod_ne a₂)] at hroots
  simp only [Polynomial.roots_X_add_C, Multiset.bind_singleton] at hroots
  have hneg := congrArg (Multiset.map (- ·)) hroots
  simp only [Multiset.map_map, Function.comp_def, neg_neg] at hneg
  have hlin : Multiset.map (fun c : F => l₀ + MvPolynomial.C c) (Finset.univ.val.map a₁) =
      Multiset.map (fun c : F => l₀ + MvPolynomial.C c) (Finset.univ.val.map a₂) :=
    congrArg (Multiset.map (fun c : F => l₀ + MvPolynomial.C c)) hneg
  simpa [Finset.prod, Multiset.map_map, Function.comp_def] using congrArg Multiset.prod hlin

end DirectPsiFactorUniqueness

/-! ## Section 3: Hessian Rank Bound for Quadratic Span of ≤ 3 Linear Forms -/

section HessianRankBound

lemma hessian2_eq_homogeneousComponent_two {F : Type*} [CommRing F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) :
    hessian2 q = hessian2 (MvPolynomial.homogeneousComponent 2 q) := by
  ext i j
  have hdeg1 : ∀ x : Fin n, (Finsupp.single x 2).degree = 2 := fun x => by
    simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  have hdeg2 : (Finsupp.single i 1 + Finsupp.single j 1).degree = 2 := by
    simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_add_index']
  by_cases hij : i = j
  · subst hij; simp [hessian2, MvPolynomial.coeff_homogeneousComponent, hdeg1]
  · simp [hessian2, MvPolynomial.coeff_homogeneousComponent, hij, hdeg2]

lemma hessian2_eq_zero_of_totalDegree_le_one {F : Type*} [CommRing F] {n : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p.totalDegree ≤ 1) :
    hessian2 p = 0 := by
  have hz : MvPolynomial.homogeneousComponent 2 p = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 2 p (lt_of_le_of_lt hp one_lt_two)
  rw [hessian2_eq_homogeneousComponent_two p, hz, hessian2_zero]

lemma isHomogeneous_mem_span_of_forall {F V : Type*} [CommRing F] {k : ℕ}
    {S : Set (MvPolynomial V F)} (hS : ∀ p ∈ S, p.IsHomogeneous k)
    {q : MvPolynomial V F} (hq : q ∈ Submodule.span F S) :
    q.IsHomogeneous k := by
  induction hq using Submodule.span_induction with
  | mem p hp => exact hS p hp
  | zero => exact MvPolynomial.isHomogeneous_zero _ _ _
  | add p₁ p₂ _ _ hp₁ hp₂ => exact hp₁.add hp₂
  | smul c p _ hp =>
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul hp

lemma hessian2_submatrix_rank_le {F : Type*} [Field F] {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (r : Fin m' → Fin m) (c : Fin n' → Fin n) :
    (A.submatrix r c).rank ≤ A.rank := by
  let proj : (Fin m → F) →ₗ[F] (Fin m' → F) :=
    { toFun := fun v i => v (r i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Submodule.span F (Set.range (A.submatrix r c).col) ≤
      Submodule.map proj (Submodule.span F (Set.range A.col)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.mem_map.mpr ⟨A.col (c j), Submodule.subset_span ⟨c j, rfl⟩, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

lemma submatrix_det_eq_zero_of_rank_lt {F : Type*} [Field F] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (hk : A.rank < k) (r : Fin k → Fin m) (c : Fin k → Fin n) :
    (A.submatrix r c).det = 0 := by
  by_contra hdet
  have hmul : (A.submatrix r c)⁻¹ * (A.submatrix r c) = 1 :=
    Matrix.nonsing_inv_mul (A.submatrix r c) (Ne.isUnit hdet)
  have hrank : k ≤ (A.submatrix r c).rank := by
    calc k = (1 : Matrix (Fin k) (Fin k) F).rank := by simp
      _ = ((A.submatrix r c)⁻¹ * (A.submatrix r c)).rank := by rw [hmul]
      _ ≤ (A.submatrix r c).rank := Matrix.rank_mul_le_right _ _
  have hle := hessian2_submatrix_rank_le A r c
  omega

/-- **Hessian Rank Bound for Quadratic Span of ≤ 3 Linear Forms**:
    If `q : MvPolynomial (Fin n) F` lies in the span of affine polynomials and products `m₁ * m₂`
    of elements from a `≤ 3`-dimensional space of degree-1 homogeneous forms `span (range b)`,
    then `Matrix.rank (hessian2 q) ≤ 3`. -/
theorem hessian2_rank_le_of_in_span_linear {F : Type*} [Field F] {n : ℕ}
    (b : Fin 3 → MvPolynomial (Fin n) F) (hb : ∀ a : Fin 3, (b a).IsHomogeneous 1)
    {q : MvPolynomial (Fin n) F}
    (hq : q ∈ Submodule.span F (affineSet F (Fin n) ∪
      { p | ∃ m₁ ∈ Submodule.span F (Set.range b),
            ∃ m₂ ∈ Submodule.span F (Set.range b), p = m₁ * m₂ })) :
    (hessian2 q).rank ≤ 3 := by
  classical
  let vecOfLin : MvPolynomial (Fin n) F →ₗ[F] (Fin n → F) :=
    { toFun := fun p i => p.coeff (Finsupp.single i 1)
      map_add' := fun p₁ p₂ => by ext i; simp
      map_smul' := fun c p => by ext i; simp }
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range fun a : Fin 3 => vecOfLin (b a))
  have hW_dim : Module.finrank F W ≤ 3 := by
    refine (finrank_span_le_card (Set.range fun a : Fin 3 => vecOfLin (b a))).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hvec_mem : ∀ m ∈ Submodule.span F (Set.range b), vecOfLin m ∈ W := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => simp [W]
    | add x y _ _ hx hy =>
      rw [map_add]
      exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul]
      exact W.smul_mem c hx
  have hcol_mem : ∀ j : Fin n, (hessian2 q).col j ∈ W := by
    induction hq using Submodule.span_induction with
    | mem p hp =>
      intro j
      rcases hp with haff | ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      · have hpdeg : p.totalDegree ≤ 1 := by
          rcases haff with ⟨c, rfl⟩ | ⟨i, rfl⟩
          · simp
          · exact MvPolynomial.totalDegree_X i |>.le
        rw [hessian2_eq_zero_of_totalDegree_le_one hpdeg]
        simp
      · have hm₁_hom : m₁.IsHomogeneous 1 :=
          isHomogeneous_mem_span_of_forall (by rintro _ ⟨a, rfl⟩; exact hb a) hm₁
        have hm₂_hom : m₂.IsHomogeneous 1 :=
          isHomogeneous_mem_span_of_forall (by rintro _ ⟨a, rfl⟩; exact hb a) hm₂
        have hcol : (hessian2 (m₁ * m₂)).col j =
            vecOfLin m₂ j • vecOfLin m₁ + vecOfLin m₁ j • vecOfLin m₂ := by
          ext i
          simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecOfLin,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [hessian2_mul_lin hm₁_hom hm₂_hom]
          ring
        rw [hcol]
        exact W.add_mem (W.smul_mem _ (hvec_mem m₁ hm₁)) (W.smul_mem _ (hvec_mem m₂ hm₂))
    | zero =>
      intro j
      rw [hessian2_zero]
      simp
    | add p₁ p₂ _ _ hp₁ hp₂ =>
      intro j
      rw [hessian2_add]
      exact W.add_mem (hp₁ j) (hp₂ j)
    | smul c p _ hp =>
      intro j
      rw [hessian2_smul]
      exact W.smul_mem c (hp j)
  rw [Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span F (Set.range (hessian2 q).col) ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hcol_mem)
  exact (Submodule.finrank_mono hle).trans hW_dim

theorem hessian2_submatrix_det_eq_zero_of_in_span_linear {F : Type*} [Field F] {n : ℕ}
    (b : Fin 3 → MvPolynomial (Fin n) F) (hb : ∀ a : Fin 3, (b a).IsHomogeneous 1)
    {q : MvPolynomial (Fin n) F}
    (hq : q ∈ Submodule.span F (Set.range fun p : Fin 3 × Fin 3 => b p.1 * b p.2))
    (r c : Fin 4 → Fin n) :
    ((hessian2 q).submatrix r c).det = 0 := by
  have hq' : q ∈ Submodule.span F (affineSet F (Fin n) ∪
      { p | ∃ m₁ ∈ Submodule.span F (Set.range b),
            ∃ m₂ ∈ Submodule.span F (Set.range b), p = m₁ * m₂ }) := by
    refine Submodule.span_mono ?_ hq
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Or.inr ⟨b i, Submodule.subset_span ⟨i, rfl⟩, b j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  exact submatrix_det_eq_zero_of_rank_lt (hessian2 q)
    (lt_of_le_of_lt (hessian2_rank_le_of_in_span_linear b hb hq') (by decide)) r c

end HessianRankBound

/-! ## Section 4: Arbitrary-Depth Lemma E.13 & Corollary E.14 (`C_∞ ≥ 6`) -/

section ArbitraryDepthE13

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

private lemma homogeneousComponent_mul_of_isHomogeneous_one {F V : Type*} [CommRing F]
    {u P : MvPolynomial V F} (hu : u.IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent 0 (u * P) = 0 ∧
      ∀ k : ℕ, MvPolynomial.homogeneousComponent (k + 1) (u * P) =
        u * MvPolynomial.homogeneousComponent k P := by
  classical
  have hP := MvPolynomial.sum_homogeneousComponent P
  constructor
  · conv_lhs => arg 2; rw [← hP]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hhom := hu.mul (MvPolynomial.homogeneousComponent_isHomogeneous i P)
    exact (MvPolynomial.homogeneousComponent_of_mem hhom).trans (ite_eq_right (by omega))
  · intro k
    conv_lhs => arg 2; rw [← hP]
    rw [Finset.mul_sum, map_sum]
    by_cases hk : k ≤ P.totalDegree
    · rw [Finset.sum_eq_single k]
      · exact MvPolynomial.homogeneousComponent_eq_self
          (by rw [add_comm]; exact hu.mul (MvPolynomial.homogeneousComponent_isHomogeneous k P))
      · intro i _ hik
        have hhom := hu.mul (MvPolynomial.homogeneousComponent_isHomogeneous i P)
        exact (MvPolynomial.homogeneousComponent_of_mem hhom).trans
          (ite_eq_right (by omega))
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
    · have hkgt : P.totalDegree < k := lt_of_not_ge hk
      rw [MvPolynomial.homogeneousComponent_eq_zero k P hkgt, mul_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hile : i ≤ P.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hhom := hu.mul (MvPolynomial.homogeneousComponent_isHomogeneous i P)
      exact (MvPolynomial.homogeneousComponent_of_mem hhom).trans
        (ite_eq_right (by omega))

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
    · have h10 : MvPolynomial.homogeneousComponent 1 (1 : MvPolynomial V F) = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero 1 1 (by simp)
      rw [List.prod_nil, h10]; exact S₀.zero_mem
    · have h20 : MvPolynomial.homogeneousComponent 2 (1 : MvPolynomial V F) = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero 2 1 (by simp)
      rw [List.prod_nil, h20]; exact Submodule.zero_mem _
  | cons u L ih =>
    have hu1 : u.totalDegree ≤ 1 := hL1 u (by simp)
    have hu_mem : MvPolynomial.homogeneousComponent 1 u ∈ S₀ := hL_mem u (by simp)
    obtain ⟨⟨cP, hcP⟩, hP1, hP2⟩ :=
      ih (fun w hw => hL1 w (by simp [hw])) (fun w hw => hL_mem w (by simp [hw]))
    let a₀ : F := u.coeff 0
    let u₁ : MvPolynomial V F := MvPolynomial.homogeneousComponent 1 u
    have hu₁_hom : u₁.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 u
    have hu_eq : u = MvPolynomial.C a₀ + u₁ := by
      have hs := MvPolynomial.sum_homogeneousComponent u
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu1 with h0 | h1
      · rw [h0, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero] at hs
        have hu₁0 : u₁ = 0 := MvPolynomial.homogeneousComponent_eq_zero 1 u (by omega)
        rw [hu₁0, add_zero, ← hs]
      · rw [h1, Finset.sum_range_succ, Finset.sum_range_one,
          MvPolynomial.homogeneousComponent_zero] at hs
        exact hs.symm
    have hmul : u * L.prod = a₀ • L.prod + u₁ * L.prod := by
      rw [hu_eq, add_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hhm := homogeneousComponent_mul_of_isHomogeneous_one (P := L.prod) hu₁_hom
    rw [List.prod_cons, hmul]
    refine ⟨⟨a₀ * cP, ?_⟩, ?_, ?_⟩
    · rw [map_add, map_smul, hcP, hhm.1, add_zero, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, ← map_mul]
    · rw [map_add, map_smul, hhm.2 0, hcP, mul_comm, ← MvPolynomial.algebraMap_eq,
        ← Algebra.smul_def]
      exact S₀.add_mem (S₀.smul_mem _ hP1) (S₀.smul_mem _ hu_mem)
    · rw [map_add, map_smul, hhm.2 1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hP2)
        (Submodule.subset_span ⟨u₁, hu_mem, MvPolynomial.homogeneousComponent 1 L.prod, hP1, rfl⟩)

private lemma mem_span_affineSet_of_totalDegree_le_one' {F V : Type*} [Field F] [Fintype V]
    {p : MvPolynomial V F} (hp : p.totalDegree ≤ 1) :
    p ∈ Submodule.span F (affineSet F V) := by
  classical
  have hcl := eq_C_add_sum_X_of_totalDegree_le_one hp
  rw [hcl]
  refine Submodule.add_mem _ (C_mem_span_affineSet _) ?_
  refine Submodule.sum_mem _ fun i _ => ?_
  have hsmul : MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i =
      (p.coeff (Finsupp.single i 1)) • MvPolynomial.X i := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (X_mem_span_affineSet i)

private lemma isUnit_mvPolynomial_eq_C {F V : Type*} [Field F]
    {u : MvPolynomial V F} (hu : IsUnit u) :
    ∃ c : F, c ≠ 0 ∧ u = MvPolynomial.C c := by
  obtain ⟨v, huv⟩ := hu
  have h0v : (v : MvPolynomial V F).totalDegree = 0 := by
    have hmul : ((v : MvPolynomial V F) * ↑v⁻¹).totalDegree = 0 := by simp
    have hv0 : (v : MvPolynomial V F) ≠ 0 := v.ne_zero
    have hvi0 : (↑v⁻¹ : MvPolynomial V F) ≠ 0 := (v⁻¹ : (MvPolynomial V F)ˣ).ne_zero
    rw [totalDegree_mul_eq hv0 hvi0] at hmul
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
      have hb_unit : IsUnit b := by
        have h1 : IsUnit (b * B.prod) := hass.isUnit_iff.mp (by simp)
        exact isUnit_of_mul_isUnit_left h1
      exact (hB b (by simp)).not_isUnit hb_unit
  | cons a A ih =>
    have ha_prime : Prime a := hA a (by simp)
    have ha_dvd : a ∣ B.prod := dvd_trans ⟨A.prod, rfl⟩ hass.dvd
    obtain ⟨b, hb_mem, hab_dvd⟩ := prime_dvd_list_prod ha_prime ha_dvd
    have hb_prime : Prime b := hB b hb_mem
    obtain ⟨c, hbc⟩ := hab_dvd
    rcases hb_prime.irreducible.isUnit_or_isUnit hbc with ha_u | hc_u
    · exact absurd ha_u ha_prime.not_isUnit
    · have hab_ass : Associated a b := by
        obtain ⟨uc, huc⟩ := hc_u
        refine ⟨uc, ?_⟩
        rw [hbc, huc]
      have hperm_b : B.Perm (b :: B.erase b) := List.perm_cons_erase hb_mem
      have hB_prod : B.prod = b * (B.erase b).prod := by
        simpa using hperm_b.prod_eq
      have hass_rest : Associated A.prod (B.erase b).prod := by
        obtain ⟨u, hu⟩ := hass
        obtain ⟨uc, huc⟩ := hc_u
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
        ih (fun x hx => hA x (by simp [hx]))
          (fun x hx => hB x (List.mem_of_mem_erase hx)) hass_rest
      exact ⟨b :: B', hperm_b.trans (List.Perm.cons b hperm_rest),
        List.Forall₂.cons hab_ass hforall⟩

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
    obtain ⟨reps, hreps_mem, hreps_pw, hreps_cov⟩ :=
      ih (fun y hy => hM y (by simp [hy]))
    by_cases hcov : ∃ g ∈ reps, Associated x g
    · refine ⟨reps, hreps_mem, hreps_pw, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hxy | hyM
      · exact hxy ▸ hcov
      · exact hreps_cov y hyM
    · refine ⟨x :: reps, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hgr
        · exact hx
        · exact hreps_mem g hgr
      · refine List.pairwise_cons.mpr ⟨fun g hgr hxa => hcov ⟨g, hgr, hxa⟩, hreps_pw⟩
      · intro y hy
        rcases List.mem_cons.mp hy with hxy | hyM
        · exact ⟨x, by simp, hxy ▸ Associated.refl x⟩
        · obtain ⟨g, hgr, hyg⟩ := hreps_cov y hyM
          exact ⟨g, by simp [hgr], hyg⟩

private lemma orbitFun_isHomogeneous_two {F : Type*} [CommRing F]
    (orb : M2Orbit) (j : Fin 4) :
    (orbitFun F orb j).IsHomogeneous 2 := by
  have hm : ∀ a b : Fin 7,
      ((MvPolynomial.X a : MvPolynomial (Fin 7) F) * MvPolynomial.X b).IsHomogeneous 2 :=
    fun a b => (MvPolynomial.isHomogeneous_X F a).mul (MvPolynomial.isHomogeneous_X F b)
  cases orb <;> fin_cases j <;> simp only [orbitFun]
  · exact (hm 0 3).add (hm 1 5)
  · exact (hm 0 4).add (hm 1 6)
  · exact hm 2 3
  · exact hm 2 4
  · exact (hm 0 3).add (hm 1 5)
  · exact (hm 0 4).add (hm 1 6)
  · exact (hm 2 3).sub (hm 0 5)
  · exact (hm 2 4).sub (hm 0 6)
  · exact (hm 0 4).add (hm 1 6)
  · exact (hm 0 5).sub (hm 1 0)
  · exact (hm 2 4).add (hm 3 6)
  · exact (hm 2 5).sub (hm 3 0)
  · exact (hm 0 0).neg.add (hm 1 5)
  · exact (hm 0 4).add (hm 1 6)
  · exact (hm 2 0).neg.add (hm 3 5)
  · exact (hm 2 4).add (hm 3 6)
  · exact ((hm 0 0).neg.sub (hm 0 3)).add (hm 1 5)
  · exact (hm 0 4).add (hm 1 6)
  · exact ((hm 2 0).neg.sub (hm 2 3)).add (hm 3 5)
  · exact (hm 2 4).add (hm 3 6)
  · exact (hm 0 4).add (hm 1 6)
  · exact (((hm 0 5).sub (hm 1 0)).sub (hm 1 3)).sub (hm 1 4)
  · exact (hm 2 4).add (hm 3 6)
  · exact (((hm 2 5).sub (hm 3 0)).sub (hm 3 3)).sub (hm 3 4)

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
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h => absurd rfl h),
    AddMonoidAlgebra.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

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
  have hf_dvd_M : f ∣ M.prod := dvd_trans hf_dvd_q hdvd
  have hM_prime : ∀ ℓ ∈ M, Prime ℓ := fun ℓ hℓ =>
    mvPolynomial_prime_of_totalDegree_one ((hM ℓ hℓ).1.totalDegree (hM ℓ hℓ).2)
  obtain ⟨ℓ, hℓM, hf_dvd_ℓ⟩ := prime_dvd_list_prod hf_prime hf_dvd_M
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

private lemma span_three_of_finrank_le_three {F V : Type*} [Field F]
    (S₀ : Submodule F (MvPolynomial V F)) [Module.Finite F S₀]
    (hS₀ : ∀ m ∈ S₀, m.IsHomogeneous 1)
    (hdim : Module.finrank F S₀ ≤ 3) :
    ∃ b : Fin 3 → MvPolynomial V F,
      (∀ a : Fin 3, (b a).IsHomogeneous 1) ∧ S₀ ≤ Submodule.span F (Set.range b) := by
  let B := Module.finBasis F S₀
  let b : Fin 3 → MvPolynomial V F := fun i =>
    if h : (i : ℕ) < Module.finrank F S₀ then (B ⟨i, h⟩ : MvPolynomial V F) else 0
  refine ⟨b, fun a => ?_, fun m hm => ?_⟩
  · dsimp only [b]
    split_ifs with h
    · exact hS₀ _ (B ⟨a, h⟩).2
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · have hm_mem : (⟨m, hm⟩ : S₀) ∈ (⊤ : Submodule F S₀) := Submodule.mem_top
    rw [← B.span_eq] at hm_mem
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm_mem
    have hm_eq : m = ∑ j : Fin (Module.finrank F S₀), f j • (B j : MvPolynomial V F) := by
      have hcoe := congrArg Subtype.val hf
      simpa [Finsupp.sum_fintype] using hcoe.symm
    rw [hm_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (f j) ?_
    have hj : (j : ℕ) < 3 := lt_of_lt_of_le j.isLt hdim
    have hbeq : (B j : MvPolynomial V F) = b ⟨j, hj⟩ := by
      dsimp only [b]; split_ifs with h
      · rfl
      · exact absurd j.isLt h
    rw [hbeq]
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

private lemma circuitSeq_gate_nonred_bounds {F : Type*} [Field F] {m : ℕ}
    (S : CircuitSeq F (Fin 7) m)
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x})) :
    (∀ i : Fin m, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree) ∧
    (∀ i : Fin m, ∀ u ∈ S.factors i, u ≠ 0) := by
  have hq : ∀ i : Fin m, S.q i ≠ 0 ∧ 2 ≤ (S.q i).totalDegree := fun i => by
    have h2 : 2 ≤ (S.q i).totalDegree := by
      by_contra hlt
      have h1 : (S.q i).totalDegree ≤ 1 := by omega
      have hmem : S.q i ∈ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x}) :=
        Submodule.span_mono Set.subset_union_left (mem_span_affineSet_of_totalDegree_le_one' h1)
      exact hnonred i hmem
    refine ⟨fun h0 => by simp [h0] at h2, h2⟩
  refine ⟨hq, fun i u hu h0 => ?_⟩
  have hprod : (S.factors i).prod = 0 := List.prod_eq_zero (h0 ▸ hu)
  rw [← S.q_eq i] at hprod
  exact (hq i).1 hprod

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
    have hL1 : ∀ w ∈ L, w.totalDegree ≤ 1 := fun w hw => h1 w (by simp [hw])
    have hLp : L.prod ≠ 0 := List.prod_ne_zero (fun hmem => hL0 0 hmem rfl)
    obtain ⟨c, hc0, hprod, hlen⟩ := ih hL0 hL1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu1 with hd0 | hd1
    · have huC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hu_c0 : u.coeff 0 ≠ 0 := fun hz => hu0 (by rw [huC, hz, map_zero])
      refine ⟨u.coeff 0 * c, mul_ne_zero hu_c0 hc0, ?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simp [hd0]), List.prod_cons, hprod, map_mul, mul_assoc]
        congr 1
      · rw [List.filter_cons_of_neg (by simp [hd0]), hlen, List.prod_cons,
          totalDegree_mul_eq hu0 hLp, hd0, zero_add]
    · refine ⟨c, hc0, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simp [hd1]), List.prod_cons, hprod, List.prod_cons]
        ring
      · rw [List.filter_cons_of_pos (by simp [hd1]), List.length_cons, hlen, List.prod_cons,
          totalDegree_mul_eq hu0 hLp, hd1]
        omega

private lemma subcase_deg_le_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (orb : M2Orbit) (horb : orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit))
    {m : ℕ} (hm : m ≤ 5) (S : CircuitSeq F (Fin 7) m)
    (hcomp : S.computes (orbitPolys F orb))
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x}))
    (hdeg2 : ∀ i : Fin m, (S.q i).totalDegree ≤ 2) : False := by
  classical
  obtain ⟨hq_ne, hu_ne⟩ := circuitSeq_gate_nonred_bounds S hnonred
  have hfac_deg1 : ∀ (i : Fin m), ∀ u ∈ S.factors i, u.totalDegree ≤ 1 := by
    intro i u hu
    by_contra hgt
    have hu2 : 2 ≤ u.totalDegree := by omega
    have hsum : ((S.factors i).map MvPolynomial.totalDegree).sum = (S.q i).totalDegree := by
      rw [S.q_eq i, totalDegree_list_prod_eq _ (hu_ne i)]
    have hperm : (S.factors i).Perm (u :: (S.factors i).erase u) := List.perm_cons_erase hu
    have hsum2 : u.totalDegree + (((S.factors i).erase u).map MvPolynomial.totalDegree).sum ≤ 2 := by
      calc u.totalDegree + (((S.factors i).erase u).map MvPolynomial.totalDegree).sum
          = ((u :: (S.factors i).erase u).map MvPolynomial.totalDegree).sum := by simp
        _ = ((S.factors i).map MvPolynomial.totalDegree).sum := ((hperm.map _).sum_eq).symm
        _ = (S.q i).totalDegree := hsum
        _ ≤ 2 := hdeg2 i
    have hrest0 : ∀ w ∈ (S.factors i).erase u, w.totalDegree = 0 := by
      intro w hw
      have hwle : w.totalDegree ≤ (((S.factors i).erase u).map MvPolynomial.totalDegree).sum :=
        List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem hw)
      omega
    have hconst : ∃ c : F, ((S.factors i).erase u).prod = MvPolynomial.C c := by
      have h0 : ((S.factors i).erase u).prod.totalDegree = 0 := by
        rw [totalDegree_list_prod_eq _ (fun w hw => hu_ne i w (List.mem_of_mem_erase hw))]
        exact List.sum_eq_zero (fun x hx => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
          exact hrest0 w hw)
      exact ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0⟩
    obtain ⟨c, hc⟩ := hconst
    have hq_eq : S.q i = c • u := by
      rw [S.q_eq i, hperm.prod_eq, List.prod_cons, hc, mul_comm,
        ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
    exact hnonred i (hq_eq ▸ Submodule.smul_mem _ c (S.factors_mem i u hu))
  have hex_lin : ∀ i : Fin m, ∃ ℓ₁ m₁ : MvPolynomial (Fin 7) F,
      ℓ₁.IsHomogeneous 1 ∧ m₁.IsHomogeneous 1 ∧
      MvPolynomial.homogeneousComponent 2 (S.q i) = ℓ₁ * m₁ := by
    intro i
    obtain ⟨c, _, hprod, hlen⟩ :=
      list_affine_filter_deg_one (S.factors i) (hu_ne i) (hfac_deg1 i)
    let L := (S.factors i).filter (fun u => decide (u.totalDegree = 1))
    have hq_deg2 : (S.q i).totalDegree = 2 := le_antisymm (hdeg2 i) (hq_ne i).2
    have hL2 : L.length = 2 := by rw [hlen, ← S.q_eq i, hq_deg2]
    have hL_deg : ∀ u ∈ L, u.totalDegree = 1 := fun u hu => by
      have hf := List.mem_filter.mp hu
      exact of_decide_eq_true hf.2
    obtain ⟨u₁, u₂, hL_eq⟩ : ∃ u₁ u₂, L = [u₁, u₂] := by
      rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨d, L'⟩⟩⟩ <;> simp at hL2
      exact ⟨a, b, rfl⟩
    have hu₁1 : u₁.totalDegree = 1 := hL_deg u₁ (by rw [hL_eq]; simp)
    have hu₂1 : u₂.totalDegree = 1 := hL_deg u₂ (by rw [hL_eq]; simp)
    have hq_eq : S.q i = (MvPolynomial.C c * u₁) * u₂ := by
      rw [S.q_eq i, hprod]
      change MvPolynomial.C c * L.prod = _
      rw [hL_eq]
      simp [mul_assoc]
    have hdeg_cu1 : (MvPolynomial.C c * u₁).totalDegree = 1 := by
      rw [← hu₁1]
      have hCne : (MvPolynomial.C c : MvPolynomial (Fin 7) F) ≠ 0 := by
        intro hc0
        rw [hc0, zero_mul] at hprod
        exact (hq_ne i).1 (by rw [S.q_eq i, hprod])
      have hu1ne : u₁ ≠ 0 := fun h0 => by simp [h0] at hu₁1
      rw [totalDegree_mul_eq hCne hu1ne, MvPolynomial.totalDegree_C, zero_add]
    have htop := homogeneousComponent_top_mul (MvPolynomial.C c * u₁) u₂
    rw [hdeg_cu1, hu₂1, ← hq_eq] at htop
    exact ⟨MvPolynomial.homogeneousComponent 1 (MvPolynomial.C c * u₁),
      MvPolynomial.homogeneousComponent 1 u₂,
      MvPolynomial.homogeneousComponent_isHomogeneous 1 _,
      MvPolynomial.homogeneousComponent_isHomogeneous 1 _, htop⟩
  choose ℓg mg hℓmg using hex_lin
  let ℓ : Fin 5 → MvPolynomial (Fin 7) F := fun k =>
    if hk : (k : ℕ) < m then ℓg ⟨k, hk⟩ else 0
  let r_m : Fin 5 → MvPolynomial (Fin 7) F := fun k =>
    if hk : (k : ℕ) < m then mg ⟨k, hk⟩ else 0
  have hqsb : QuadraticSpanBound F (Fin 7) (orbitPolys F orb) 5 := by
    refine ⟨ℓ, r_m, fun k => ?_, fun p hp => ?_⟩
    · dsimp only [ℓ, r_m]
      split_ifs with hk
      · exact ⟨(hℓmg ⟨k, hk⟩).1, (hℓmg ⟨k, hk⟩).2.1⟩
      · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _⟩
    · have hp_mem := hcomp p hp
      rw [orbitPolys_eq_orbitFun] at hp
      have hp_hom2 : p.IsHomogeneous 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact orbitFun_isHomogeneous_two orb _
      have hhom_mem : MvPolynomial.homogeneousComponent 2 p ∈
          Submodule.span F (Set.range fun k : Fin 5 => ℓ k * r_m k) := by
        have hp_map := Submodule.mem_map_of_mem
          (f := (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) 2)) hp_mem
        rw [Submodule.map_span] at hp_map
        refine Submodule.span_le.mpr ?_ hp_map
        rintro _ ⟨q, hq, rfl⟩
        rcases hq with haff | ⟨i, rfl⟩
        · have hq1 : q.totalDegree ≤ 1 := by
            rcases haff with ⟨c, rfl⟩ | ⟨v, rfl⟩
            · simp
            · exact (MvPolynomial.totalDegree_X v).le
          rw [MvPolynomial.homogeneousComponent_eq_zero 2 q (by omega)]
          exact Submodule.zero_mem _
        · have hi5 : (i : ℕ) < 5 := lt_of_lt_of_le i.isLt hm
          refine Submodule.subset_span ⟨⟨i, hi5⟩, ?_⟩
          dsimp only [ℓ, r_m]
          split_ifs with h
          · exact (hℓmg i).2.2.symm
          · exact absurd i.isLt h
      rw [MvPolynomial.homogeneousComponent_eq_self hp_hom2] at hhom_mem
      exact hhom_mem
  have horb5 : orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at horb ⊢
    rcases horb with rfl | rfl | rfl | rfl <;> simp
  exact orbit_c2_ge_six F h2 orb horb5 hqsb

private lemma circuitSeq_linearIndependent_v {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (orb : M2Orbit) (horb : orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit))
    {m : ℕ} (S : CircuitSeq F (Fin 7) m) (hcomp : S.computes (orbitPolys F orb)) :
    ∃ (aff : Fin 4 → MvPolynomial (Fin 7) F) (v : Fin 4 → Fin m → F),
      (∀ j, (aff j).totalDegree ≤ 1) ∧
      (∀ j, orbitFun F orb j = aff j + ∑ i : Fin m, v j i • S.q i) ∧
      LinearIndependent F v := by
  classical
  have hT_mem : ∀ j : Fin 4, orbitFun F orb j ∈ Submodule.span F (affineSet F (Fin 7) ∪ Set.range S.q) := by
    intro j
    apply hcomp
    rw [orbitPolys_eq_orbitFun]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  have hspan_v : ∀ j : Fin 4, ∃ (aff : MvPolynomial (Fin 7) F) (v : Fin m → F),
      aff.totalDegree ≤ 1 ∧ orbitFun F orb j = aff + ∑ i : Fin m, v i • S.q i := by
    intro j
    have hj := hT_mem j
    rw [Submodule.span_union, Submodule.mem_sup] at hj
    obtain ⟨aff, haff, qpart, hqpart, hsum⟩ := hj
    have haff_deg : aff.totalDegree ≤ 1 := by
      refine totalDegree_le_one_of_mem_span_affine_const ?_ haff
      rintro g (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · simp
      · exact (MvPolynomial.totalDegree_X i).le
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hqpart
    refine ⟨aff, fun i => f i, haff_deg, ?_⟩
    rw [← hsum, ← hf, Finsupp.sum_fintype]
    intro; simp
  choose aff v haff_deg hv_eq using hspan_v
  refine ⟨aff, v, haff_deg, hv_eq, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hT0 : ∑ j : Fin 4, c j • orbitFun F orb j =
      (∑ j : Fin 4, c j • aff j) + ∑ i : Fin m, (∑ j : Fin 4, c j * v j i) • S.q i := by
    calc ∑ j : Fin 4, c j • orbitFun F orb j
        = ∑ j : Fin 4, c j • (aff j + ∑ i : Fin m, v j i • S.q i) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hv_eq j]
      _ = (∑ j : Fin 4, c j • aff j) + ∑ j : Fin 4, ∑ i : Fin m, (c j * v j i) • S.q i := by
            simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      _ = (∑ j : Fin 4, c j • aff j) + ∑ i : Fin m, (∑ j : Fin 4, c j * v j i) • S.q i := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul]
  have hc0 : ∑ i : Fin m, (∑ j : Fin 4, c j * v j i) • S.q i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
    rw [hci, zero_smul]
  rw [hc0, add_zero] at hT0
  have hdeg1 : (∑ j : Fin 4, c j • orbitFun F orb j).totalDegree ≤ 1 := by
    rw [hT0]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (haff_deg j)
  have hhom2_zero : MvPolynomial.homogeneousComponent 2 (∑ j : Fin 4, c j • orbitFun F orb j) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 2 _ (by omega)
  have hhom2 : (∑ j : Fin 4, c j • orbitFun F orb j).IsHomogeneous 2 := by
    change (∑ j : Fin 4, c j • orbitFun F orb j) ∈ MvPolynomial.homogeneousSubmodule (Fin 7) F 2
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (c j) (orbitFun_isHomogeneous_two orb j)
  rw [MvPolynomial.homogeneousComponent_eq_self hhom2] at hhom2_zero
  have horb5 : orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at horb ⊢
    rcases horb with rfl | rfl | rfl | rfl <;> simp
  exact Fintype.linearIndependent_iff.mp (orbit_linearIndependent F h2 orb horb5) c hhom2_zero

private lemma subcase_m_le_4 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (orb : M2Orbit) (horb : orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit))
    {m : ℕ} (hm4 : m ≤ 4) (S : CircuitSeq F (Fin 7) m)
    (hcomp : S.computes (orbitPolys F orb))
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x})) :
    False := by
  classical
  by_cases hdeg2 : ∀ i : Fin m, (S.q i).totalDegree ≤ 2
  · exact subcase_deg_le_two h2 orb horb (by omega) S hcomp hnonred hdeg2
  · push Not at hdeg2
    obtain ⟨i₀, hi₀⟩ := hdeg2
    have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let D : ℕ := Finset.univ.sup fun i : Fin m => (S.q i).totalDegree
    obtain ⟨i_top, _, hi_top⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m)) hne_m
      (fun i => (S.q i).totalDegree)
    have hD_eq : (S.q i_top).totalDegree = D := hi_top.symm
    have hD3 : 3 ≤ D := by
      have hle : (S.q i₀).totalDegree ≤ D :=
        Finset.le_sup (f := fun i : Fin m => (S.q i).totalDegree) (Finset.mem_univ i₀)
      omega
    obtain ⟨hq_ne, _⟩ := circuitSeq_gate_nonred_bounds S hnonred
    obtain ⟨aff, v, haff_deg, hv_eq, hv_li⟩ :=
      circuitSeq_linearIndependent_v h2 orb horb S hcomp
    let Q_D : Fin m → MvPolynomial (Fin 7) F := fun i =>
      MvPolynomial.homogeneousComponent D (S.q i)
    have hQ_zero : ∀ j : Fin 4, ∑ i : Fin m, v j i • Q_D i = 0 := by
      intro j
      have hTd : (orbitFun F orb j).totalDegree ≤ 2 := (orbitFun_isHomogeneous_two orb j).totalDegree_le
      have h0T : MvPolynomial.homogeneousComponent D (orbitFun F orb j) = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero D _ (by omega)
      have h0aff : MvPolynomial.homogeneousComponent D (aff j) = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero D _ (lt_of_le_of_lt (haff_deg j) (by omega))
      have hcongr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) D) (hv_eq j)
      rw [h0T, map_add, h0aff, zero_add, map_sum] at hcongr
      simp_rw [map_smul] at hcongr
      exact hcongr.symm
    have htop : Submodule.span F (Set.range v) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank F (Submodule.span F (Set.range v)) ≤ m := by
        simpa [Module.finrank_fintype_fun_eq_card] using
          Submodule.finrank_le (Submodule.span F (Set.range v))
      rw [finrank_span_eq_card hv_li, Fintype.card_fin] at hle ⊢
      have hm_eq : m = 4 := by omega
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hm_eq]
    have hsingle_mem : Pi.single i_top (1 : F) ∈ Submodule.span F (Set.range v) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hsingle_mem
    have hQD_zero : Q_D i_top = 0 := by
      have hsum : Pi.single i_top (1 : F) = ∑ j : Fin 4, f j • v j := by
        rw [← hf, Finsupp.sum_fintype]; intro; simp
      calc Q_D i_top = ∑ i : Fin m, ((Pi.single i_top (1 : F) : Fin m → F) i) • Q_D i := by
            rw [Finset.sum_eq_single i_top]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ i_top) h
        _ = ∑ i : Fin m, (∑ j : Fin 4, f j • v j) i • Q_D i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [congrFun hsum i]
        _ = ∑ j : Fin 4, f j • ∑ i : Fin m, v j i • Q_D i := by
            simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
              Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hQ_zero j, smul_zero]
    have hQD_ne : Q_D i_top ≠ 0 := by
      dsimp only [Q_D]
      rw [← hD_eq]
      exact homogeneousComponent_top_ne_zero (hq_ne i_top).1
    exact hQD_ne hQD_zero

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
    have hperm := list_perm_filter_not (P g) L
    have hprod_split : L.prod = (L.filter (P g)).prod * (L.filter (fun x => !P g x)).prod := by
      simpa [List.prod_append] using hperm.prod_eq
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
    (_hl₀ : l₀.IsHomogeneous 1) (_hl₀0 : l₀ ≠ 0)
    (hass : Associated (MvPolynomial.homogeneousComponent 1 u) l₀) :
    ∃ c a : F, c ≠ 0 ∧ u = MvPolynomial.C c * (l₀ + MvPolynomial.C a) := by
  obtain ⟨c', hc'0, hce⟩ := associated_of_isHomogeneous_one_iff.mp hass.symm
  have hsum := MvPolynomial.sum_homogeneousComponent u
  rw [hu1, Finset.sum_range_succ, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero] at hsum
  have hce' : MvPolynomial.homogeneousComponent 1 u = MvPolynomial.C c' * l₀ := by
    rw [hce, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  let a₀ : F := c'⁻¹ * u.coeff 0
  refine ⟨c', a₀, hc'0, ?_⟩
  conv_lhs => rw [← hsum]
  rw [hce', mul_add, ← map_mul, show c' * a₀ = u.coeff 0 by simp [a₀, ← mul_assoc, mul_inv_cancel₀ hc'0],
    add_comm]

private lemma affine_product_eq_of_diff_le_two {F V : Type*} [Field F]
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
  have hM₀ : ∀ ℓ ∈ M₀, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 := by
    intro ℓ hℓ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
    refine ⟨MvPolynomial.homogeneousComponent_isHomogeneous 1 u, ?_⟩
    have := homogeneousComponent_top_ne_zero (hL₀ne u hu)
    rwa [hL₀1 u hu] at this
  have hM_k : ∀ ℓ ∈ M_k, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 := by
    intro ℓ hℓ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
    refine ⟨MvPolynomial.homogeneousComponent_isHomogeneous 1 u, ?_⟩
    have := homogeneousComponent_top_ne_zero (hL_kne u hu)
    rwa [hL_k1 u hu] at this
  have hP₀_top : MvPolynomial.homogeneousComponent D P₀ = MvPolynomial.C c₀ * M₀.prod := by
    have hsum : (L₀.map MvPolynomial.totalDegree).sum = D := by
      have : L₀.map MvPolynomial.totalDegree = List.replicate D 1 :=
        List.ext_get (by simp [D]) (fun i h1 h2 => by simpa using hL₀1 _ (List.get_mem L₀ ⟨i, by simpa [D] using h1⟩))
      rw [this, List.sum_replicate, smul_eq_mul, mul_one]
    have hL₀deg : L₀.prod.totalDegree = D := (totalDegree_list_prod_eq L₀ hL₀ne).trans hsum
    have hcC : (MvPolynomial.C c₀ : MvPolynomial V F).totalDegree = 0 := MvPolynomial.totalDegree_C c₀
    have htop := homogeneousComponent_top_mul (MvPolynomial.C c₀) L₀.prod
    have hhomC : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C c₀ : MvPolynomial V F) =
        MvPolynomial.C c₀ :=
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C V c₀)
    rw [hcC, zero_add, hL₀deg, ← hP₀, hhomC] at htop
    have htopL := homogeneousComponent_top_list_prod L₀ hL₀ne
    rw [hsum] at htopL
    have hmap : L₀.map (fun u => MvPolynomial.homogeneousComponent u.totalDegree u) = M₀ :=
      List.map_congr_left fun u hu => by dsimp only [hom1]; rw [hL₀1 u hu]
    rw [htop, htopL, hmap]
  have hL_k_len : L_k.length = D := by
    have hP₀_ne : MvPolynomial.homogeneousComponent D P₀ ≠ 0 := by
      rw [hP₀_top]
      refine mul_ne_zero (by simp [hc₀]) (List.prod_ne_zero ?_)
      intro h0; obtain ⟨_, hm0⟩ := (hM₀ 0 h0); exact hm0 rfl
    have hP_k_ne : MvPolynomial.homogeneousComponent D P_k ≠ 0 := hP_top ▸ hP₀_ne
    have hdeg_eq : P_k.totalDegree = D := by
      by_contra hne
      have hC_deg : (MvPolynomial.C c_k : MvPolynomial V F).totalDegree = 0 := MvPolynomial.totalDegree_C c_k
      have hPk_deg : P_k.totalDegree = (L_k.map MvPolynomial.totalDegree).sum := by
        rw [hP_k, totalDegree_mul_eq (by simp [hc_k]) (List.prod_ne_zero (fun h0 => hL_kne 0 h0 rfl)),
          hC_deg, zero_add, totalDegree_list_prod_eq L_k hL_kne]
      have hle : P_k.totalDegree < D := by
        by_contra hge
        have hgt : D < P_k.totalDegree := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hne)
        have hP₀_deg : P₀.totalDegree = D := by
          rw [hP₀, totalDegree_mul_eq (by simp [hc₀]) (List.prod_ne_zero (fun h0 => hL₀ne 0 h0 rfl)),
            MvPolynomial.totalDegree_C, zero_add, totalDegree_list_prod_eq L₀ hL₀ne]
          have : L₀.map MvPolynomial.totalDegree = List.replicate D 1 :=
            List.ext_get (by simp [D]) (fun i h1 _ => by simpa using hL₀1 _ (List.get_mem L₀ ⟨i, by simpa [D] using h1⟩))
          rw [this, List.sum_replicate, smul_eq_mul, mul_one]
        have hdiff_deg : (P_k - P₀).totalDegree = P_k.totalDegree := by
          rw [sub_eq_add_neg, add_comm]
          have hnegP₀ : (-P₀).totalDegree < P_k.totalDegree := by
            rw [MvPolynomial.totalDegree_neg, hP₀_deg]
            exact hgt
          exact MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hnegP₀
        omega
      exact hP_k_ne (MvPolynomial.homogeneousComponent_eq_zero D P_k hle)
    have hsum : (L_k.map MvPolynomial.totalDegree).sum = L_k.length := by
      have : L_k.map MvPolynomial.totalDegree = List.replicate L_k.length 1 :=
        List.ext_get (by simp) (fun i h1 _ => by simpa using hL_k1 _ (List.get_mem L_k ⟨i, by simpa using h1⟩))
      rw [this, List.sum_replicate, smul_eq_mul, mul_one]
    rw [hP_k, totalDegree_mul_eq (by simp [hc_k]) (List.prod_ne_zero (fun h0 => hL_kne 0 h0 rfl)),
      MvPolynomial.totalDegree_C, zero_add, totalDegree_list_prod_eq L_k hL_kne, hsum] at hdeg_eq
    exact hdeg_eq
  have hP_k_top : MvPolynomial.homogeneousComponent D P_k = MvPolynomial.C c_k * M_k.prod := by
    have hsum : (L_k.map MvPolynomial.totalDegree).sum = D := by
      have : L_k.map MvPolynomial.totalDegree = List.replicate L_k.length 1 :=
        List.ext_get (by simp) (fun i h1 _ => by simpa using hL_k1 _ (List.get_mem L_k ⟨i, by simpa using h1⟩))
      rw [this, List.sum_replicate, smul_eq_mul, mul_one, hL_k_len]
    have hL_kdeg : L_k.prod.totalDegree = D := (totalDegree_list_prod_eq L_k hL_kne).trans hsum
    have hcC : (MvPolynomial.C c_k : MvPolynomial V F).totalDegree = 0 := MvPolynomial.totalDegree_C c_k
    have htop := homogeneousComponent_top_mul (MvPolynomial.C c_k) L_k.prod
    have hhomC : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C c_k : MvPolynomial V F) =
        MvPolynomial.C c_k :=
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C V c_k)
    rw [hcC, zero_add, hL_kdeg, ← hP_k, hhomC] at htop
    have htopL := homogeneousComponent_top_list_prod L_k hL_kne
    rw [hsum] at htopL
    have hmap : L_k.map (fun u => MvPolynomial.homogeneousComponent u.totalDegree u) = M_k :=
      List.map_congr_left fun u hu => by dsimp only [hom1]; rw [hL_k1 u hu]
    rw [htop, htopL, hmap]
  have hass_prod : Associated M_k.prod M₀.prod := by
    refine ⟨⟨MvPolynomial.C (c_k * c₀⁻¹), MvPolynomial.C (c₀ * c_k⁻¹),
      by rw [← map_mul, show (c_k * c₀⁻¹) * (c₀ * c_k⁻¹) = 1 by field_simp, map_one],
      by rw [← map_mul, show (c₀ * c_k⁻¹) * (c_k * c₀⁻¹) = 1 by field_simp, map_one]⟩, ?_⟩
    have heq := hP_top
    rw [hP_k_top, hP₀_top] at heq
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
    have hu_dvd : hom1 u ∣ M₀.prod := dvd_trans (List.dvd_prod huM) hass_prod.dvd
    obtain ⟨ℓ, hℓM₀, hdvd_ℓ⟩ := prime_dvd_list_prod (hM_k_prime _ huM) hu_dvd
    obtain ⟨w, hℓw⟩ := hdvd_ℓ
    rcases (hM₀_prime ℓ hℓM₀).irreducible.isUnit_or_isUnit hℓw with huu | hwu
    · exact absurd huu (hM_k_prime _ huM).not_isUnit
    · obtain ⟨uc, huc⟩ := hwu
      have hass_uℓ : Associated (hom1 u) ℓ := ⟨uc, by rw [hℓw, huc]⟩
      obtain ⟨g, hgr, hℓg⟩ := hreps_cov ℓ hℓM₀
      exact ⟨g, hgr, hass_uℓ.trans hℓg⟩
  have hclass_ass : ∀ g ∈ reps, ∃ α : F, α ≠ 0 ∧
      (L_k.filter (fun u => decide (Associated (hom1 u) g))).prod =
        MvPolynomial.C α * (L₀.filter (fun u => decide (Associated (hom1 u) g))).prod := by
    intro g hg
    obtain ⟨hg1, hg0⟩ := hreps_mem g hg
    let p_g : MvPolynomial V F → Bool := fun u => decide (Associated (hom1 u) g)
    let L_in0 := L₀.filter p_g
    let L_out0 := L₀.filter (fun u => !p_g u)
    let L_ink := L_k.filter p_g
    let L_outk := L_k.filter (fun u => !p_g u)
    let m₀ := L_in0.length
    have hm₀_eq : L_ink.length = m₀ := by
      let q_g : MvPolynomial V F → Bool := fun x => decide (Associated x g)
      have hq_inv : ∀ x y : MvPolynomial V F, Associated x y → q_g x = q_g y := fun x y hxy => by
        simp only [q_g, decide_eq_decide]
        exact ⟨fun h1 => hxy.symm.trans h1, fun h1 => hxy.trans h1⟩
      have h1 : L_ink.length = (M_k.filter q_g).length := by
        simp [L_ink, p_g, q_g, M_k, List.filter_map, Function.comp_def]
      have h2 : m₀ = (M₀.filter q_g).length := by
        simp [m₀, L_in0, p_g, q_g, M₀, List.filter_map, Function.comp_def]
      rw [h1, h2, forall₂_associated_filter_length q_g hq_inv hfa_B', (hperm_B'.filter _).length_eq]
    have hmD : m₀ + 3 ≤ D := by
      have hlen_sum : L_in0.length + L_out0.length = D := by
        simpa [L_in0, L_out0, D] using (list_perm_filter_not p_g L₀).length_eq.symm
      by_contra hlt
      have hout_le : L_out0.length ≤ 2 := by omega
      let S₀ := Submodule.span F { ℓ | ℓ ∈ M₀ }
      let s_bset : Finset (MvPolynomial V F) := insert g (L_out0.map hom1).toFinset
      have hle_span : S₀ ≤ Submodule.span F (s_bset : Set (MvPolynomial V F)) := by
        rw [Submodule.span_le]
        intro ℓ hℓ
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
        by_cases hpu : p_g u = true
        · have hass : Associated (hom1 u) g := of_decide_eq_true hpu
          obtain ⟨c, _, hc⟩ := associated_of_isHomogeneous_one_iff.mp hass.symm
          rw [hc]
          exact Submodule.smul_mem _ c (Submodule.subset_span (by simp [s_bset]))
        · have hu_out : u ∈ L_out0 := List.mem_filter.mpr ⟨hu, by simp [hpu]⟩
          exact Submodule.subset_span (by simp [s_bset]; exact Or.inr ⟨u, hu_out, rfl⟩)
      have : Module.Finite F (Submodule.span F (s_bset : Set (MvPolynomial V F))) :=
        Module.Finite.span_of_finite F s_bset.finite_toSet
      have hcard_le : s_bset.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((List.toFinset_card_le _).trans (by simp; omega)))
      have hdim_le : Module.finrank F S₀ ≤ 3 :=
        (Submodule.finrank_mono hle_span).trans
          ((finrank_span_finset_le_card s_bset).trans hcard_le)
      change Module.finrank F (Submodule.span F { ℓ | ℓ ∈ L₀.map (MvPolynomial.homogeneousComponent 1) }) ≤ 3 at hdim_le
      exact absurd hdim4 (by omega)
    have hsplit : ∀ (L : List (MvPolynomial V F)) (c_L : F) (hc_L : c_L ≠ 0)
        (hL1 : ∀ u ∈ L, u.totalDegree = 1) (hlenL : L.length = D) (hlen_in : (L.filter p_g).length = m₀),
        ∃ (c_in : F) (a_in : Fin m₀ → F) (R : MvPolynomial V F),
          c_in ≠ 0 ∧ R.totalDegree = D - m₀ ∧
          (L.filter p_g).prod = MvPolynomial.C c_in * ∏ j : Fin m₀, (g + MvPolynomial.C (a_in j)) ∧
          MvPolynomial.C c_L * L.prod = (∏ j : Fin m₀, (g + MvPolynomial.C (a_in j))) * R ∧
          MvPolynomial.homogeneousComponent (D - m₀) R =
            MvPolynomial.C (c_L * c_in) * ((L.filter (fun u => !p_g u)).map hom1).prod := by
      intro L c_L hc_L hL1 hlenL hlen_in
      let Lin := L.filter p_g
      let Lout := L.filter (fun u => !p_g u)
      have hpermL := list_perm_filter_not p_g L
      have hLin_ex : ∃ (c_in : F) (a_in : Fin Lin.length → F),
          c_in ≠ 0 ∧ Lin.prod = MvPolynomial.C c_in * ∏ j : Fin Lin.length, (g + MvPolynomial.C (a_in j)) := by
        have hLin_shift : ∀ u ∈ Lin, ∃ c a : F, c ≠ 0 ∧ u = MvPolynomial.C c * (g + MvPolynomial.C a) := by
          intro u hu
          have hmf := List.mem_filter.mp hu
          exact affine_factor_shift (hL1 u hmf.1) hg1 hg0 (of_decide_eq_true hmf.2)
        choose cu au hcu0 hcu_eq using fun (j : Fin Lin.length) => hLin_shift (Lin[j]) (List.get_mem Lin j)
        refine ⟨∏ j : Fin Lin.length, cu j, au, Finset.prod_ne_zero_iff.mpr (fun j _ => hcu0 j), ?_⟩
        calc Lin.prod = (List.ofFn fun j : Fin Lin.length => Lin[j]).prod := by simp
          _ = ∏ j : Fin Lin.length, Lin[j] := by rw [List.prod_ofFn]
          _ = ∏ j : Fin Lin.length, (MvPolynomial.C (cu j) * (g + MvPolynomial.C (au j))) := by
              refine Finset.prod_congr rfl fun j _ => hcu_eq j
          _ = (∏ j : Fin Lin.length, MvPolynomial.C (cu j)) *
                ∏ j : Fin Lin.length, (g + MvPolynomial.C (au j)) := Finset.prod_mul_distrib
          _ = MvPolynomial.C (∏ j : Fin Lin.length, cu j) *
                ∏ j : Fin Lin.length, (g + MvPolynomial.C (au j)) := by rw [map_prod]
      obtain ⟨c_in, a_in', hc_in0, hLin_prod⟩ := hLin_ex
      let e : Fin m₀ ≃ Fin Lin.length := finCongr hlen_in.symm
      let a_in : Fin m₀ → F := a_in' ∘ e
      have hLin_m₀ : Lin.prod = MvPolynomial.C c_in * ∏ j : Fin m₀, (g + MvPolynomial.C (a_in j)) := by
        rw [hLin_prod]
        congr 1
        exact (Fintype.prod_equiv e (fun j => g + MvPolynomial.C (a_in j))
          (fun j => g + MvPolynomial.C (a_in' j)) (fun j => by simp [a_in])).symm
      let R := MvPolynomial.C (c_L * c_in) * Lout.prod
      have hLout_1 : ∀ u ∈ Lout, u.totalDegree = 1 := fun u hu => hL1 u (List.mem_filter.mp hu).1
      have hLout_ne : ∀ u ∈ Lout, u ≠ 0 := fun u hu h0 => by have := hLout_1 u hu; simp [h0] at this
      have hLout_len : Lout.length = D - m₀ := by
        have hlen_p := hpermL.length_eq
        simp only [List.length_append] at hlen_p
        have hsum : m₀ + Lout.length = D := by
          rw [← hlen_in, ← hlenL]
          exact hlen_p.symm
        omega
      have hLout_sum : (Lout.map MvPolynomial.totalDegree).sum = D - m₀ := by
        have : Lout.map MvPolynomial.totalDegree = List.replicate Lout.length 1 :=
          List.ext_get (by simp) (fun i h1 _ => by simpa using hLout_1 _ (List.get_mem Lout ⟨i, by simpa using h1⟩))
        rw [this, List.sum_replicate, smul_eq_mul, mul_one, hLout_len]
      have hLout_deg : Lout.prod.totalDegree = D - m₀ :=
        (totalDegree_list_prod_eq Lout hLout_ne).trans hLout_sum
      have hC_ne : (MvPolynomial.C (c_L * c_in) : MvPolynomial V F) ≠ 0 := by simp [hc_L, hc_in0]
      have hLout_p_ne : Lout.prod ≠ 0 := List.prod_ne_zero (fun h0 => hLout_ne 0 h0 rfl)
      refine ⟨c_in, a_in, R, hc_in0, ?_, hLin_m₀, ?_, ?_⟩
      · rw [totalDegree_mul_eq hC_ne hLout_p_ne, MvPolynomial.totalDegree_C, zero_add, hLout_deg]
      · calc MvPolynomial.C c_L * L.prod = MvPolynomial.C c_L * (Lin.prod * Lout.prod) := by
              simpa [List.prod_append] using congrArg (MvPolynomial.C c_L * ·) hpermL.prod_eq
          _ = MvPolynomial.C c_L * ((MvPolynomial.C c_in * ∏ j : Fin m₀, (g + MvPolynomial.C (a_in j))) * Lout.prod) := by
              rw [hLin_m₀]
          _ = (∏ j : Fin m₀, (g + MvPolynomial.C (a_in j))) * (MvPolynomial.C (c_L * c_in) * Lout.prod) := by
              rw [map_mul]; ring
      · have htop := homogeneousComponent_top_mul (MvPolynomial.C (c_L * c_in)) Lout.prod
        have hhomC : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C (c_L * c_in) : MvPolynomial V F) =
            MvPolynomial.C (c_L * c_in) :=
          MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C V _)
        rw [MvPolynomial.totalDegree_C, zero_add, hLout_deg, hhomC] at htop
        have htopL := homogeneousComponent_top_list_prod Lout hLout_ne
        rw [hLout_sum] at htopL
        have hmap : Lout.map (fun u => MvPolynomial.homogeneousComponent u.totalDegree u) =
            (L.filter (fun u => !p_g u)).map hom1 :=
          List.map_congr_left fun u hu => by dsimp only [hom1]; rw [hLout_1 u hu]
        rw [htop, htopL, hmap]
    obtain ⟨c_in0, a_in0, R₀, hc_in0, hR₀_deg, hLin0_prod, hP₀_split, hR₀_top⟩ :=
      hsplit L₀ c₀ hc₀ hL₀1 rfl rfl
    obtain ⟨c_ink, a_ink, R_k, hc_ink, hRk_deg, hLink_prod, hPk_split, hRk_top⟩ :=
      hsplit L_k c_k hc_k hL_k1 hL_k_len hm₀_eq
    have hlin_top_g : ∀ c : F, (g + MvPolynomial.C c).totalDegree = 1 ∧
        hom1 (g + MvPolynomial.C c) = g := by
      intro c
      have hdeg1 : (g + MvPolynomial.C c).totalDegree = 1 := by
        rw [add_comm]
        have hc0' : (MvPolynomial.C c : MvPolynomial V F).totalDegree < g.totalDegree := by
          rw [MvPolynomial.totalDegree_C, hg1.totalDegree hg0]; omega
        rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hc0', hg1.totalDegree hg0]
      refine ⟨hdeg1, ?_⟩
      dsimp only [hom1]
      rw [map_add, MvPolynomial.homogeneousComponent_eq_self hg1,
        MvPolynomial.homogeneousComponent_eq_zero 1 (MvPolynomial.C c) (by simp), add_zero]
    have hprod_top : ∀ a : Fin m₀ → F,
        (∏ j : Fin m₀, (g + MvPolynomial.C (a j))).totalDegree = m₀ ∧
        MvPolynomial.homogeneousComponent m₀ (∏ j : Fin m₀, (g + MvPolynomial.C (a j))) = g ^ m₀ := by
      intro a
      have hne : ∀ j ∈ (Finset.univ : Finset (Fin m₀)), g + MvPolynomial.C (a j) ≠ 0 := by
        intro j _ h0
        have := (hlin_top_g (a j)).1
        simp [h0] at this
      have hdeg_s := totalDegree_finset_prod_eq Finset.univ (fun j => g + MvPolynomial.C (a j)) hne
      have hsum_m₀ : ∑ j : Fin m₀, (g + MvPolynomial.C (a j)).totalDegree = m₀ := by
        simp_rw [fun j => (hlin_top_g (a j)).1]
        simp
      refine ⟨hdeg_s.trans hsum_m₀, ?_⟩
      have htop_f := homogeneousComponent_top_finset_prod Finset.univ (fun j => g + MvPolynomial.C (a j)) hne
      rw [hsum_m₀] at htop_f
      rw [htop_f]
      refine (Finset.prod_congr rfl fun j _ => ?_).trans
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      rw [(hlin_top_g (a j)).1]
      exact (hlin_top_g (a j)).2
    have hR_top_eq : MvPolynomial.homogeneousComponent (D - m₀) R_k =
        MvPolynomial.homogeneousComponent (D - m₀) R₀ := by
      have hD_add : D = m₀ + (D - m₀) := (Nat.add_sub_cancel' (by omega)).symm
      have hPk_d := homogeneousComponent_top_mul (∏ j : Fin m₀, (g + MvPolynomial.C (a_ink j))) R_k
      have hP0_d := homogeneousComponent_top_mul (∏ j : Fin m₀, (g + MvPolynomial.C (a_in0 j))) R₀
      rw [(hprod_top a_ink).1, hRk_deg, ← hD_add, ← hPk_split, ← hP_k, (hprod_top a_ink).2] at hPk_d
      rw [(hprod_top a_in0).1, hR₀_deg, ← hD_add, ← hP₀_split, ← hP₀, (hprod_top a_in0).2] at hP0_d
      have hgm : g ^ m₀ ≠ 0 := pow_ne_zero m₀ hg0
      exact mul_left_cancel₀ hgm (hPk_d.symm.trans (hP_top.trans hP0_d))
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
        have hw_m0 : hom1 w ∈ M₀ := List.mem_map_of_mem hw_out.1
        have hw_prime : Prime (hom1 w) := hM₀_prime _ hw_m0
        obtain ⟨q', hq'⟩ := hgdvd
        rcases hw_prime.irreducible.isUnit_or_isUnit hq' with hgu | hqu
        · exact absurd hgu hg_prime.not_isUnit
        · obtain ⟨uc, huc⟩ := hqu
          have hass_wg : Associated (hom1 w) g := Associated.symm ⟨uc, by rw [hq', huc]⟩
          have hfalse : p_g w = true := decide_eq_true hass_wg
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
      obtain ⟨αr, hαr0, hαr⟩ := ih (fun g' hg' => hrs g' (by simp [hg']))
      refine ⟨αg * αr, mul_ne_zero hαg0 hαr0, ?_⟩
      simp only [List.map_cons, List.prod_cons, hαg, hαr, map_mul]
      ring
  obtain ⟨α_all, hα_all0, hα_all⟩ := hpart_ass reps (fun _ hg => hg)
  have hcov_L₀ : ∀ u ∈ L₀, ∃ g ∈ reps, (fun g u => decide (Associated (hom1 u) g)) g u = true :=
    fun u hu => by obtain ⟨g, hgr, hass⟩ := hreps_cov (hom1 u) (List.mem_map_of_mem hu); exact ⟨g, hgr, decide_eq_true hass⟩
  have hcov_Lk : ∀ u ∈ L_k, ∃ g ∈ reps, (fun g u => decide (Associated (hom1 u) g)) g u = true :=
    fun u hu => by obtain ⟨g, hgr, hass⟩ := hreps_cov_k u hu; exact ⟨g, hgr, decide_eq_true hass⟩
  have hdisj : reps.Pairwise (fun g₁ g₂ => ∀ u, ¬ (decide (Associated (hom1 u) g₁) = true ∧
      decide (Associated (hom1 u) g₂) = true)) := by
    refine hreps_pw.imp ?_
    intro g₁ g₂ hne u ⟨h1, h2⟩
    exact hne ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
  have hL_eq : L_k.prod = MvPolynomial.C α_all * L₀.prod := by
    rw [list_prod_partition_by_reps _ reps L_k hcov_Lk hdisj,
      list_prod_partition_by_reps _ reps L₀ hcov_L₀ hdisj]
    exact hα_all
  let β := c_k * α_all * c₀⁻¹
  have hP_rel : P_k = MvPolynomial.C β * P₀ := by
    have hCβ : (MvPolynomial.C c_k : MvPolynomial V F) * MvPolynomial.C α_all =
        MvPolynomial.C β * MvPolynomial.C c₀ := by
      rw [← map_mul, ← map_mul, show c_k * α_all = β * c₀ by simp [β, mul_assoc, inv_mul_cancel₀ hc₀]]
    rw [hP_k, hP₀, hL_eq, ← mul_assoc, hCβ, mul_assoc]
  have hP₀_top_ne : MvPolynomial.homogeneousComponent D P₀ ≠ 0 := by
    rw [hP₀_top]
    refine mul_ne_zero (by simp [hc₀]) (List.prod_ne_zero ?_)
    intro h0; obtain ⟨_, hm0⟩ := hM₀ 0 h0; exact hm0 rfl
  have htop_β := hP_top
  rw [hP_rel, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul] at htop_β
  have hβ1 : β = 1 := by
    conv_rhs at htop_β => rw [← one_smul F (MvPolynomial.homogeneousComponent D P₀)]
    exact smul_left_injective F hP₀_top_ne htop_β
  rw [hP_rel, hβ1, map_one, one_mul]

private lemma gate_not_in_span_T_of_deg_le_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (orb : M2Orbit) (horb : orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit))
    {m : ℕ} (S : CircuitSeq F (Fin 7) m)
    (hnonred : ∀ i : Fin m, S.q i ∉ Submodule.span F (affineSet F (Fin 7) ∪ {x | ∃ j < i, S.q j = x}))
    (k : Fin m) (hk2 : (S.q k).totalDegree ≤ 2)
    (hspanT : S.q k ∈ Submodule.span F (affineSet F (Fin 7) ∪ Set.range (orbitFun F orb))) :
    False := by
  classical
  obtain ⟨hq_ne, hu_ne⟩ := circuitSeq_gate_nonred_bounds S hnonred
  have hfac_deg1 : ∀ u ∈ S.factors k, u.totalDegree ≤ 1 := by
    intro u hu
    by_contra hgt
    have hu2 : 2 ≤ u.totalDegree := by omega
    have hperm : (S.factors k).Perm (u :: (S.factors k).erase u) := List.perm_cons_erase hu
    have hsum : ((S.factors k).map MvPolynomial.totalDegree).sum = (S.q k).totalDegree := by
      rw [S.q_eq k, totalDegree_list_prod_eq _ (hu_ne k)]
    have hsum2 : u.totalDegree + (((S.factors k).erase u).map MvPolynomial.totalDegree).sum ≤ 2 := by
      calc u.totalDegree + (((S.factors k).erase u).map MvPolynomial.totalDegree).sum
          = ((u :: (S.factors k).erase u).map MvPolynomial.totalDegree).sum := by simp
        _ = ((S.factors k).map MvPolynomial.totalDegree).sum := (hperm.map _).sum_eq.symm
        _ = (S.q k).totalDegree := hsum
        _ ≤ 2 := hk2
    have hrest0 : ∀ w ∈ (S.factors k).erase u, w.totalDegree = 0 := fun w hw => by
      have := List.single_le_sum (fun x _ => Nat.zero_le x) w.totalDegree (List.mem_map.mpr ⟨w, hw, rfl⟩)
      omega
    have h0 : ((S.factors k).erase u).prod.totalDegree = 0 := by
      rw [totalDegree_list_prod_eq _ (fun w hw => hu_ne k w (List.mem_of_mem_erase hw))]
      exact List.sum_eq_zero (fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hrest0 w hw)
    let c_e : F := ((S.factors k).erase u).prod.coeff 0
    have hc : ((S.factors k).erase u).prod = MvPolynomial.C c_e :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hq_eq : S.q k = c_e • u := by
      rw [S.q_eq k, hperm.prod_eq, List.prod_cons, hc, mul_comm,
        ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
    exact hnonred k (hq_eq ▸ Submodule.smul_mem _ _ (S.factors_mem k u hu))
  obtain ⟨c, hc0, hprod, hlen⟩ := list_affine_filter_deg_one (S.factors k) (hu_ne k) hfac_deg1
  let L := (S.factors k).filter (fun u => decide (u.totalDegree = 1))
  have hqk2 : (S.q k).totalDegree = 2 := le_antisymm hk2 (hq_ne k).2
  have hL2 : L.length = 2 := by rw [hlen, ← S.q_eq k, hqk2]
  obtain ⟨u₁, u₂, hL_eq⟩ : ∃ u₁ u₂, L = [u₁, u₂] := by
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨d, L'⟩⟩⟩ <;> simp at hL2
    exact ⟨a, b, rfl⟩
  have hL_deg : ∀ u ∈ L, u.totalDegree = 1 := fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
  have hu₁1 : u₁.totalDegree = 1 := hL_deg u₁ (by rw [hL_eq]; simp)
  have hu₂1 : u₂.totalDegree = 1 := hL_deg u₂ (by rw [hL_eq]; simp)
  have hq_mul : S.q k = (MvPolynomial.C c * u₁) * u₂ := by
    rw [S.q_eq k, hprod]; change MvPolynomial.C c * L.prod = _; rw [hL_eq]; simp [mul_assoc]
  have hu₁ne : u₁ ≠ 0 := fun h0 => by simp [h0] at hu₁1
  have hcu1 : (MvPolynomial.C c * u₁).totalDegree = 1 := by
    rw [totalDegree_mul_eq (by simp [hc0]) hu₁ne, MvPolynomial.totalDegree_C, zero_add, hu₁1]
  have htop := homogeneousComponent_top_mul (MvPolynomial.C c * u₁) u₂
  rw [hcu1, hu₂1, ← hq_mul] at htop
  rw [Submodule.span_union, Submodule.mem_sup] at hspanT
  obtain ⟨aff, haff, qpart, hqpart, hsum⟩ := hspanT
  have haff_deg : aff.totalDegree ≤ 1 := by
    refine totalDegree_le_one_of_mem_span_affine_const ?_ haff
    rintro g (⟨c', rfl⟩ | ⟨i, rfl⟩) <;> simp
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hqpart
  have hsum2 : S.q k = aff + ∑ j : Fin 4, f j • orbitFun F orb j := by
    rw [← hsum, ← hf, Finsupp.sum_fintype]; intro; simp
  have hhom_congr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) 2) hsum2
  rw [map_add, MvPolynomial.homogeneousComponent_eq_zero 2 aff (by omega), zero_add, map_sum,
    htop] at hhom_congr
  simp_rw [map_smul] at hhom_congr
  have hhom_T : ∀ j : Fin 4, MvPolynomial.homogeneousComponent 2 (orbitFun F orb j) = orbitFun F orb j :=
    fun j => MvPolynomial.homogeneousComponent_eq_self (orbitFun_isHomogeneous_two orb j)
  simp_rw [hhom_T] at hhom_congr
  have hfn : ∀ j : Fin 4, f j = 0 := congrFun <|
    orbit_no_rank2 F h2 orb horb (fun j => f j)
      (MvPolynomial.homogeneousComponent 1 (MvPolynomial.C c * u₁))
      (MvPolynomial.homogeneousComponent 1 u₂)
      (MvPolynomial.homogeneousComponent_isHomogeneous 1 _)
      (MvPolynomial.homogeneousComponent_isHomogeneous 1 _) hhom_congr.symm
  have hqk1 : S.q k = aff := by simp [hsum2, hfn]
  exact hnonred k (Submodule.span_mono Set.subset_union_left (hqk1 ▸ haff))

/-- **Lemma E.13 (Arbitrary-Depth CircuitSeq Lower Bound `C_∞ ≥ 6`)** for Orbits `2, 3b, 4, 5`
    over EVERY field `F` with `(2 : F) ≠ 0`. -/
theorem lemma_e13_arbitrary_depth :
    ∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      ∀ orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
        ∀ (m : ℕ) (S : CircuitSeq F (Fin 7) m),
          S.computes (orbitPolys F orb) → 6 ≤ m := by
  intro F _ h2 orb horb m₀ S₀ hS₀
  classical
  by_contra hm6
  have hm5 : m₀ ≤ 5 := by omega
  obtain ⟨m, S, hm_le, hcomp, hnonred⟩ :=
    reduce_circuitSeq_nonredundant F (Fin 7) m₀ S₀ (orbitPolys F orb) hS₀
  by_cases hm4 : m ≤ 4
  · exact subcase_m_le_4 h2 orb horb hm4 S hcomp hnonred
  · have hm5' : m = 5 := by omega
    subst hm5'
    by_cases hdeg2 : ∀ i : Fin 5, (S.q i).totalDegree ≤ 2
    · exact subcase_deg_le_two h2 orb horb le_rfl S hcomp hnonred hdeg2
    · push Not at hdeg2
      obtain ⟨i_gt, hi_gt⟩ := hdeg2
      let D : ℕ := Finset.univ.sup fun i : Fin 5 => (S.q i).totalDegree
      obtain ⟨i_top, _, hi_top⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 5))
        ⟨i_gt, Finset.mem_univ i_gt⟩ (fun i => (S.q i).totalDegree)
      have hD_eq : (S.q i_top).totalDegree = D := hi_top.symm
      have hD3 : 3 ≤ D := by
        have hle := Finset.le_sup (f := fun i : Fin 5 => (S.q i).totalDegree) (Finset.mem_univ i_gt)
        omega
      obtain ⟨hq_ne, hu_ne⟩ := circuitSeq_gate_nonred_bounds S hnonred
      obtain ⟨aff, v, haff_deg, hv_eq, hv_li⟩ :=
        circuitSeq_linearIndependent_v h2 orb horb S hcomp
      let Q : ℕ → Fin 5 → MvPolynomial (Fin 7) F := fun d i => MvPolynomial.homogeneousComponent d (S.q i)
      have hQ_zero : ∀ d : ℕ, 3 ≤ d → ∀ j : Fin 4, ∑ i : Fin 5, v j i • Q d i = 0 := by
        intro d hd j
        have hTd : (orbitFun F orb j).totalDegree ≤ 2 := (orbitFun_isHomogeneous_two orb j).totalDegree_le
        have h0T : MvPolynomial.homogeneousComponent d (orbitFun F orb j) = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero d _ (by omega)
        have h0aff : MvPolynomial.homogeneousComponent d (aff j) = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero d _ (lt_of_le_of_lt (haff_deg j) (by omega))
        have hcongr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) d) (hv_eq j)
        rw [h0T, map_add, h0aff, zero_add, map_sum] at hcongr
        simp_rw [map_smul] at hcongr
        exact hcongr.symm
      have hQD_ne : Q D i_top ≠ 0 := by
        dsimp only [Q]; rw [← hD_eq]; exact homogeneousComponent_top_ne_zero (hq_ne i_top).1
      obtain ⟨r, hr_top, hr_eq, hr_zero⟩ :=
        fin5_kernel_rank_four_fact (Q D) i_top hQD_ne v hv_li (hQ_zero D hD3)
      have hr_ne : ∀ k : Fin 5, r k ≠ 0 := by
        intro k hrk0
        obtain ⟨d, hd⟩ := hr_zero k hrk0
        have hsum_single : S.q k = (∑ j : Fin 4, d j • orbitFun F orb j) - ∑ j : Fin 4, d j • aff j := by
          have h1 : ∑ j : Fin 4, d j • orbitFun F orb j =
              (∑ j : Fin 4, d j • aff j) + ∑ i : Fin 5, (∑ j : Fin 4, d j * v j i) • S.q i := by
            calc ∑ j : Fin 4, d j • orbitFun F orb j
                = ∑ j : Fin 4, d j • (aff j + ∑ i : Fin 5, v j i • S.q i) := by
                    refine Finset.sum_congr rfl fun j _ => by rw [hv_eq j]
              _ = (∑ j : Fin 4, d j • aff j) + ∑ j : Fin 4, ∑ i : Fin 5, (d j * v j i) • S.q i := by
                    simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
              _ = (∑ j : Fin 4, d j • aff j) + ∑ i : Fin 5, (∑ j : Fin 4, d j * v j i) • S.q i := by
                    congr 1; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul]
          have h2' : ∑ i : Fin 5, (∑ j : Fin 4, d j * v j i) • S.q i = S.q k := by
            calc ∑ i : Fin 5, (∑ j : Fin 4, d j * v j i) • S.q i
                = ∑ i : Fin 5, ((∑ j : Fin 4, d j • v j) i) • S.q i := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              _ = ∑ i : Fin 5, ((Pi.single k (1 : F) : Fin 5 → F) i) • S.q i := by
                    refine Finset.sum_congr rfl fun i _ => by rw [← hd]
              _ = S.q k := by
                    rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
                      (fun h => absurd (Finset.mem_univ k) h)]
                    simp
          rw [h2'] at h1; rw [h1]; abel
        have hqk2 : (S.q k).totalDegree ≤ 2 := by
          rw [hsum_single]
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
          · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
            exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (orbitFun_isHomogeneous_two orb j).totalDegree_le
          · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
            exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (le_trans (haff_deg j) (by omega))
        have hqk_mem : S.q k ∈ Submodule.span F (affineSet F (Fin 7) ∪ Set.range (orbitFun F orb)) := by
          rw [hsum_single, sub_eq_add_neg]
          refine Submodule.add_mem _ ?_ (Submodule.neg_mem _ ?_)
          · exact Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
          · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
            exact Submodule.span_mono Set.subset_union_left (mem_span_affineSet_of_totalDegree_le_one' (haff_deg j))
        exact gate_not_in_span_T_of_deg_le_two h2 orb horb S hnonred k hqk2 hqk_mem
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
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ i_top) h
      have hv_ker : ∀ j : Fin 4, v j ∈ LinearMap.ker rDot := fun j => by
        rw [LinearMap.mem_ker]
        have hsum : (∑ k : Fin 5, r k * v j k) • Q D i_top = 0 := by
          rw [Finset.sum_smul]
          calc ∑ k : Fin 5, (r k * v j k) • Q D i_top
              = ∑ k : Fin 5, v j k • (r k • Q D i_top) := by
                  refine Finset.sum_congr rfl fun k _ => by rw [mul_comm, smul_smul]
            _ = ∑ k : Fin 5, v j k • Q D k := by simp_rw [← hr_eq]
            _ = 0 := hQ_zero D hD3 j
        exact (smul_eq_zero.mp hsum).resolve_right hQD_ne
      have hspan_eq_ker : Submodule.span F (Set.range v) = LinearMap.ker rDot := by
        have hrng1 : Module.finrank F (LinearMap.range rDot) = 1 := by
          refine le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_self F)) ?_
          have hne_bot : LinearMap.range rDot ≠ ⊥ := fun hbot => hrDot_ne (LinearMap.range_eq_bot.mp hbot)
          by_contra hlt
          exact hne_bot (Submodule.finrank_eq_zero.mp (by omega))
        have hker4 : Module.finrank F (LinearMap.ker rDot) = 4 := by
          have := LinearMap.finrank_range_add_finrank_ker rDot
          have hdom : Module.finrank F (Fin 5 → F) = 5 := Module.finrank_fintype_fun_eq_card F
          omega
        exact Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_ker))
          (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, hker4])
      have hQd_all : ∀ d : ℕ, 3 ≤ d → ∀ k : Fin 5, Q d k = r k • Q d i_top := by
        intro d hd k
        let w : Fin 5 → F := Pi.single k 1 - r k • Pi.single i_top 1
        have hw_ker : w ∈ LinearMap.ker rDot := by
          rw [LinearMap.mem_ker]
          dsimp only [rDot, LinearMap.coe_mk, AddHom.coe_mk, w]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
          have hs1 : ∑ x : Fin 5, r x * (Pi.single k (1 : F) : Fin 5 → F) x = r k := by
            rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
              (fun h => absurd (Finset.mem_univ k) h)]
            simp
          have hs2 : ∑ x : Fin 5, r x * (r k * (Pi.single i_top (1 : F) : Fin 5 → F) x) = r k := by
            rw [Finset.sum_eq_single i_top (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
              (fun h => absurd (Finset.mem_univ i_top) h)]
            simp [hr_top]
          rw [hs1, hs2, sub_self]
        rw [← hspan_eq_ker] at hw_ker
        obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw_ker
        have hw_sum : w = ∑ j : Fin 4, f j • v j := by
          rw [← hf, Finsupp.sum_fintype]; intro; simp
        have hQ_sub : Q d k - r k • Q d i_top = ∑ i : Fin 5, w i • Q d i := by
          have hs1 : ∑ i : Fin 5, ((Pi.single k (1 : F) : Fin 5 → F) i) • Q d i = Q d k := by
            rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
              (fun h => absurd (Finset.mem_univ k) h)]
            simp
          have hs2 : ∑ i : Fin 5, (r k * (Pi.single i_top (1 : F) : Fin 5 → F) i) • Q d i = r k • Q d i_top := by
            rw [Finset.sum_eq_single i_top (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
              (fun h => absurd (Finset.mem_univ i_top) h)]
            simp
          simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib]
          rw [hs1, hs2]
        have hQ_0 : ∑ i : Fin 5, w i • Q d i = 0 := by
          calc ∑ i : Fin 5, w i • Q d i
              = ∑ i : Fin 5, (∑ j : Fin 4, f j • v j) i • Q d i := by
                  refine Finset.sum_congr rfl fun i _ => by rw [congrFun hw_sum i]
            _ = ∑ j : Fin 4, f j • ∑ i : Fin 5, v j i • Q d i := by
                  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
                    Finset.smul_sum, smul_smul]
                  rw [Finset.sum_comm]
            _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hQ_zero d hd j, smul_zero]
        exact sub_eq_zero.mp (hQ_sub.trans hQ_0)
      let P : Fin 5 → MvPolynomial (Fin 7) F := fun k => (r k)⁻¹ • S.q k
      have hPk_top : ∀ k : Fin 5, MvPolynomial.homogeneousComponent D (P k) = Q D i_top := fun k => by
        dsimp only [P]
        rw [map_smul]
        change (r k)⁻¹ • Q D k = Q D i_top
        rw [hr_eq k, smul_smul, inv_mul_cancel₀ (hr_ne k), one_smul]
      have hP_diff : ∀ k : Fin 5, (P k - P 0).totalDegree ≤ 2 := fun k => by
        apply totalDegree_le_two_of_homogeneousComponent_eq_zero
        intro d hd
        rw [map_sub]
        dsimp only [P]
        rw [map_smul, map_smul]
        change (r k)⁻¹ • Q d k - (r 0)⁻¹ • Q d 0 = 0
        rw [hQd_all d hd k, hQd_all d hd 0, smul_smul, smul_smul,
          inv_mul_cancel₀ (hr_ne k), inv_mul_cancel₀ (hr_ne 0), sub_self]
      let diff2 : Fin 4 → MvPolynomial (Fin 7) F := fun a =>
        MvPolynomial.homogeneousComponent 2 (P a.succ - P 0)
      have hspan_diff2 : Submodule.span F (Set.range (orbitFun F orb)) =
          Submodule.span F (Set.range diff2) := by
        have hle : Submodule.span F (Set.range (orbitFun F orb)) ≤ Submodule.span F (Set.range diff2) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          have hv0 := hv_ker j
          rw [LinearMap.mem_ker] at hv0
          dsimp only [rDot, LinearMap.coe_mk, AddHom.coe_mk] at hv0
          have hT_eq : orbitFun F orb j =
              aff j + ∑ k : Fin 5, (v j k * r k) • (P k - P 0) := by
            rw [hv_eq j]
            congr 1
            have h0 : (∑ k : Fin 5, v j k * r k) • P 0 = 0 := by
              rw [show (∑ k : Fin 5, v j k * r k) = 0 by simpa [mul_comm] using hv0, zero_smul]
            calc ∑ k : Fin 5, v j k • S.q k
                = ∑ k : Fin 5, (v j k * r k) • P k := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    dsimp only [P]
                    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hr_ne k), mul_one]
              _ = ∑ k : Fin 5, (v j k * r k) • (P k - P 0) + (∑ k : Fin 5, v j k * r k) • P 0 := by
                    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [smul_sub, sub_add_cancel]
              _ = ∑ k : Fin 5, (v j k * r k) • (P k - P 0) := by rw [h0, add_zero]
          have hcongr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) 2) hT_eq
          rw [MvPolynomial.homogeneousComponent_eq_self (orbitFun_isHomogeneous_two orb j),
            map_add, MvPolynomial.homogeneousComponent_eq_zero 2 (aff j) (by have := haff_deg j; omega),
            zero_add, map_sum, Fin.sum_univ_succ] at hcongr
          simp only [sub_self, map_zero, smul_zero, zero_add, map_smul] at hcongr
          rw [hcongr]
          exact Submodule.sum_mem _ fun a _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
        have horb5 : orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at horb ⊢
          rcases horb with rfl | rfl | rfl | rfl <;> simp
        have hdimT : Module.finrank F (Submodule.span F (Set.range (orbitFun F orb))) = 4 := by
          rw [finrank_span_eq_card (orbit_linearIndependent F h2 orb horb5), Fintype.card_fin]
        have : Module.Finite F (Submodule.span F (Set.range (orbitFun F orb))) :=
          Module.Finite.span_of_finite F (Set.finite_range _)
        have : Module.Finite F (Submodule.span F (Set.range diff2)) :=
          Module.Finite.span_of_finite F (Set.finite_range diff2)
        have hdimD2 : Module.finrank F (Submodule.span F (Set.range diff2)) ≤ 4 :=
          (finrank_range_le_card diff2).trans_eq (Fintype.card_fin 4)
        have hle_rank := Submodule.finrank_mono hle
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      have hdiff2_mem : ∀ k : Fin 5, MvPolynomial.homogeneousComponent 2 (P k - P 0) ∈
          Submodule.span F (Set.range (orbitFun F orb)) := by
        intro k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨a, rfl⟩
        · simp
        · rw [hspan_diff2]; exact Submodule.subset_span ⟨a, rfl⟩
      have hq0_degD : (S.q 0).totalDegree = D := by
        by_contra hne
        have hlt : (S.q 0).totalDegree < D :=
          lt_of_le_of_ne (Finset.le_sup (f := fun i : Fin 5 => (S.q i).totalDegree) (Finset.mem_univ 0)) hne
        have h0' : Q D 0 = 0 := MvPolynomial.homogeneousComponent_eq_zero D (S.q 0) hlt
        rw [hr_eq 0] at h0'
        exact (smul_eq_zero.mp h0').elim (hr_ne 0) hQD_ne
      have hfac0_deg1 : ∀ u ∈ S.factors 0, u.totalDegree ≤ 1 := by
        intro u hu
        have humem := S.factors_mem 0 u hu
        have hempty : {x : MvPolynomial (Fin 7) F | ∃ j < (0 : Fin 5), S.q j = x} = ∅ := by
          ext x; simp
        rw [hempty, Set.union_empty] at humem
        exact totalDegree_le_one_of_mem_span_affine_const (by
          rintro g (⟨c', rfl⟩ | ⟨i, rfl⟩) <;> simp) humem
      obtain ⟨α₀, hα₀0, hL₀_prod, hL₀_len⟩ :=
        list_affine_filter_deg_one (S.factors 0) (hu_ne 0) hfac0_deg1
      let L₀ := (S.factors 0).filter (fun u => decide (u.totalDegree = 1))
      have hL₀_deg1 : ∀ u ∈ L₀, u.totalDegree = 1 :=
        fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
      have hL₀_lenD : L₀.length = D := by rw [hL₀_len, ← S.q_eq 0, hq0_degD]
      have hQ0_top : Q D 0 = MvPolynomial.C α₀ * (L₀.map (MvPolynomial.homogeneousComponent 1)).prod := by
        have hL₀ne : ∀ u ∈ L₀, u ≠ 0 := fun u hu h0 => by have := hL₀_deg1 u hu; simp [h0] at this
        have hsum : (L₀.map MvPolynomial.totalDegree).sum = D := by
          have : L₀.map MvPolynomial.totalDegree = List.replicate D 1 :=
            List.ext_get (by simp [hL₀_lenD]) (fun i h1 _ => by
              simpa using hL₀_deg1 _ (List.get_mem L₀ ⟨i, by simpa [hL₀_lenD] using h1⟩))
          rw [this, List.sum_replicate, smul_eq_mul, mul_one]
        have htop := homogeneousComponent_top_mul (MvPolynomial.C α₀) L₀.prod
        have hhomC : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C α₀ : MvPolynomial (Fin 7) F) =
            MvPolynomial.C α₀ :=
          MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C _ _)
        rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_list_prod_eq L₀ hL₀ne, hsum,
          ← hL₀_prod, ← S.q_eq 0, hhomC] at htop
        have htopL := homogeneousComponent_top_list_prod L₀ hL₀ne
        rw [hsum] at htopL
        have hmap : L₀.map (fun u => MvPolynomial.homogeneousComponent u.totalDegree u) =
            L₀.map (MvPolynomial.homogeneousComponent 1) :=
          List.map_congr_left fun u hu => by rw [hL₀_deg1 u hu]
        dsimp only [Q]
        rw [htop, htopL, hmap]
      have hQ0_top' : Q D 0 = MvPolynomial.C α₀ * (L₀.map (MvPolynomial.homogeneousComponent 1)).prod :=
        hQ0_top
      have hfac_all_deg1 : ∀ k : Fin 5, ∀ u ∈ S.factors k, u.totalDegree ≤ 1 := by
        intro k u hu
        have hqk_degD : (S.q k).totalDegree = D := by
          by_contra hne
          have hlt := lt_of_le_of_ne (Finset.le_sup (f := fun i : Fin 5 => (S.q i).totalDegree) (Finset.mem_univ k)) hne
          have h0' : Q D k = 0 := MvPolynomial.homogeneousComponent_eq_zero D (S.q k) hlt
          rw [hr_eq k] at h0'
          exact (smul_eq_zero.mp h0').elim (hr_ne k) hQD_ne
        have humem := S.factors_mem k u hu
        rw [Submodule.span_union, Submodule.mem_sup] at humem
        obtain ⟨aff_u, haff_u, qpart_u, hqpart_u, hsum_u⟩ := humem
        have haff_u_deg : aff_u.totalDegree ≤ 1 := totalDegree_le_one_of_mem_span_affine_const (by
          rintro g (⟨c', rfl⟩ | ⟨i, rfl⟩) <;> simp) haff_u
        have hqpart_ex : ∀ qp : MvPolynomial (Fin 7) F,
            qp ∈ Submodule.span F {x | ∃ j < k, S.q j = x} →
            ∃ b : Fin 5 → F, (∀ j : Fin 5, ¬ j < k → b j = 0) ∧
              qp = ∑ j : Fin 5, b j • S.q j := by
          intro qp hqp
          induction hqp using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨j, hj, rfl⟩ := hx
            refine ⟨Pi.single j 1, fun i hi => ?_, ?_⟩
            · have hij : i ≠ j := by rintro rfl; exact hi hj
              simp [Pi.single_eq_of_ne hij]
            rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
              (fun h => absurd (Finset.mem_univ j) h)]
            simp
          | zero => exact ⟨0, by simp, by simp⟩
          | add x y _ _ hx hy =>
            obtain ⟨bx, hbx, rfl⟩ := hx
            obtain ⟨by', hby, rfl⟩ := hy
            refine ⟨bx + by', fun i hi => by simp [hbx i hi, hby i hi], ?_⟩
            rw [← Finset.sum_add_distrib]; simp only [Pi.add_apply, add_smul]
          | smul c x _ hx =>
            obtain ⟨bx, hbx, rfl⟩ := hx
            refine ⟨c • bx, fun i hi => by simp [hbx i hi], ?_⟩
            rw [Finset.smul_sum]; simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
        obtain ⟨b, hb_lt, hqpart_eq⟩ := hqpart_ex qpart_u hqpart_u
        let β : F := ∑ j : Fin 5, b j * r j
        have hu_eq : u = aff_u + β • P 0 + ∑ j : Fin 5, (b j * r j) • (P j - P 0) := by
          rw [← hsum_u, hqpart_eq]
          have hsplit_q : ∑ j : Fin 5, b j • S.q j =
              β • P 0 + ∑ j : Fin 5, (b j * r j) • (P j - P 0) := by
            calc ∑ j : Fin 5, b j • S.q j
                = ∑ j : Fin 5, (b j * r j) • P j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    dsimp only [P]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hr_ne j), mul_one]
              _ = β • P 0 + ∑ j : Fin 5, (b j * r j) • (P j - P 0) := by
                    simp only [β, Finset.sum_smul, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [smul_sub, add_sub_cancel]
          rw [hsplit_q, add_assoc]
        have hβ0 : β = 0 := by
          by_contra hβne
          have htop_u := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) D) hu_eq
          have h0aff : MvPolynomial.homogeneousComponent D aff_u = 0 :=
            MvPolynomial.homogeneousComponent_eq_zero D aff_u (by omega)
          have h0diff : MvPolynomial.homogeneousComponent D (∑ j : Fin 5, (b j * r j) • (P j - P 0)) = 0 := by
            rw [map_sum]
            exact Finset.sum_eq_zero fun j _ => by
              rw [map_smul, MvPolynomial.homogeneousComponent_eq_zero D _ (lt_of_le_of_lt (hP_diff j) (by omega)),
                smul_zero]
          rw [map_add, map_add, h0aff, zero_add, h0diff, add_zero, map_smul, hPk_top 0] at htop_u
          have huD_ne : MvPolynomial.homogeneousComponent D u ≠ 0 := by
            rw [htop_u]; exact smul_ne_zero hβne hQD_ne
          have hu_ge_D : D ≤ u.totalDegree := by
            by_contra hlt
            exact huD_ne (MvPolynomial.homogeneousComponent_eq_zero D u (by omega))
          have hperm := List.perm_cons_erase hu
          have hsum_all : ((S.factors k).map MvPolynomial.totalDegree).sum = D := by
            rw [← totalDegree_list_prod_eq _ (hu_ne k), ← S.q_eq k, hqk_degD]
          have hsum_e : u.totalDegree + (((S.factors k).erase u).map MvPolynomial.totalDegree).sum = D := by
            calc u.totalDegree + (((S.factors k).erase u).map MvPolynomial.totalDegree).sum
                = ((u :: (S.factors k).erase u).map MvPolynomial.totalDegree).sum := by simp
              _ = ((S.factors k).map MvPolynomial.totalDegree).sum := (hperm.map _).sum_eq.symm
              _ = D := hsum_all
          have hrest0 : ∀ w ∈ (S.factors k).erase u, w.totalDegree = 0 := fun w hw => by
            have := List.single_le_sum (fun x _ => Nat.zero_le x) w.totalDegree (List.mem_map.mpr ⟨w, hw, rfl⟩)
            omega
          have h0_e : ((S.factors k).erase u).prod.totalDegree = 0 := by
            rw [totalDegree_list_prod_eq _ (fun w hw => hu_ne k w (List.mem_of_mem_erase hw))]
            exact List.sum_eq_zero (fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hrest0 w hw)
          let c_e : F := ((S.factors k).erase u).prod.coeff 0
          have hc_e : ((S.factors k).erase u).prod = MvPolynomial.C c_e :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0_e
          have hqk_eq : S.q k = c_e • u := by
            rw [S.q_eq k, hperm.prod_eq, List.prod_cons, hc_e, mul_comm,
              ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
          exact hnonred k (hqk_eq ▸ Submodule.smul_mem _ _ (S.factors_mem k u hu))
        rw [hβ0, zero_smul, add_zero] at hu_eq
        have hu_le2 : u.totalDegree ≤ 2 := by
          rw [hu_eq]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) ?_)
          refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
          exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (hP_diff j)
        by_contra hgt1
        have hu2 : u.totalDegree = 2 := by omega
        let u₂ := MvPolynomial.homogeneousComponent 2 u
        have hu₂_ne : u₂ ≠ 0 := by
          dsimp only [u₂]; rw [← hu2]; exact homogeneousComponent_top_ne_zero (hu_ne k u hu)
        have hu₂_hom : u₂.IsHomogeneous 2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 u
        have hu₂_deg : u₂.totalDegree = 2 := hu₂_hom.totalDegree hu₂_ne
        have hu₂_spanT : u₂ ∈ Submodule.span F (Set.range (orbitFun F orb)) := by
          have hcongr := congrArg (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) 2) hu_eq
          rw [map_add, MvPolynomial.homogeneousComponent_eq_zero 2 aff_u (by omega), zero_add, map_sum] at hcongr
          simp_rw [map_smul] at hcongr
          rw [show u₂ = _ from hcongr]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hdiff2_mem j)
        have hu₂_dvd : u₂ ∣ (L₀.map (MvPolynomial.homogeneousComponent 1)).prod := by
          have hperm := List.perm_cons_erase hu
          have hqk_mul : S.q k = u * ((S.factors k).erase u).prod := by
            rw [S.q_eq k, hperm.prod_eq, List.prod_cons]
          let w := ((S.factors k).erase u).prod
          have hw_ne : w ≠ 0 := fun hw0 => (hq_ne k).1 (by dsimp only [w] at hw0; rw [hqk_mul, hw0, mul_zero])
          have hw_deg : u.totalDegree + w.totalDegree = D := by
            rw [← totalDegree_mul_eq (hu_ne k u hu) hw_ne, ← hqk_mul, hqk_degD]
          have htop_k := homogeneousComponent_top_mul u w
          rw [← hqk_mul, hw_deg, hu2] at htop_k
          have hQDk_eq : Q D k = MvPolynomial.C (r k * (r 0)⁻¹ * α₀) *
              (L₀.map (MvPolynomial.homogeneousComponent 1)).prod := by
            rw [hr_eq k, ← show (r 0)⁻¹ • Q D 0 = Q D i_top from by
              rw [hr_eq 0, smul_smul, inv_mul_cancel₀ (hr_ne 0), one_smul]]
            rw [hQ0_top', smul_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
          change Q D k = u₂ * MvPolynomial.homogeneousComponent w.totalDegree w at htop_k
          rw [hQDk_eq] at htop_k
          have hcinv : (MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ : MvPolynomial (Fin 7) F) *
              MvPolynomial.C (r k * (r 0)⁻¹ * α₀) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (hr_ne k) (inv_ne_zero (hr_ne 0))) hα₀0),
              map_one]
          refine ⟨MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ * MvPolynomial.homogeneousComponent w.totalDegree w, ?_⟩
          calc (L₀.map (MvPolynomial.homogeneousComponent 1)).prod
              = 1 * (L₀.map (MvPolynomial.homogeneousComponent 1)).prod := (one_mul _).symm
            _ = MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ *
                  (MvPolynomial.C (r k * (r 0)⁻¹ * α₀) *
                    (L₀.map (MvPolynomial.homogeneousComponent 1)).prod) := by
                  rw [← hcinv, mul_assoc]
            _ = u₂ * (MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ *
                  MvPolynomial.homogeneousComponent w.totalDegree w) := by
                  rw [htop_k, mul_left_comm]
        have hM₀_mem : ∀ ℓ ∈ L₀.map (MvPolynomial.homogeneousComponent 1), ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 := by
          intro ℓ hℓ
          obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hℓ
          refine ⟨MvPolynomial.homogeneousComponent_isHomogeneous 1 u₀, ?_⟩
          have hu₀ne : u₀ ≠ 0 := fun h0 => by have := hL₀_deg1 u₀ hu₀; simp [h0] at this
          have := homogeneousComponent_top_ne_zero hu₀ne
          rwa [hL₀_deg1 u₀ hu₀] at this
        obtain ⟨c₂, ℓ₁, ℓ₂, hℓ₁, hℓ₂, hu₂_fac⟩ := dvd_prime_list_of_totalDegree_two hu₂_hom hu₂_deg hM₀_mem hu₂_dvd
        obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu₂_spanT
        have hsum_T : ∑ j : Fin 4, f j • orbitFun F orb j = (c₂ • ℓ₁) * ℓ₂ := by
          rw [← hu₂_fac, ← hf, Finsupp.sum_fintype]; intro; simp
        have hsmul_hom : (c₂ • ℓ₁).IsHomogeneous 1 := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← zero_add 1]
          exact (MvPolynomial.isHomogeneous_C (Fin 7) c₂).mul hℓ₁
        have hfn := congrFun (orbit_no_rank2 F h2 orb horb (fun j => f j) (c₂ • ℓ₁) ℓ₂ hsmul_hom hℓ₂ hsum_T)
        have hu₂0 : u₂ = 0 := by simp [hu₂_fac, ← hsum_T, hfn]
        exact hu₂_ne hu₂0
      let M₀ := L₀.map (MvPolynomial.homogeneousComponent 1)
      let S₀ := Submodule.span F { ℓ : MvPolynomial (Fin 7) F | ℓ ∈ M₀ }
      have hM₀_hom : ∀ ℓ ∈ M₀, ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 := by
        intro ℓ hℓ
        obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hℓ
        refine ⟨MvPolynomial.homogeneousComponent_isHomogeneous 1 u₀, ?_⟩
        have hu₀ne : u₀ ≠ 0 := fun h0 => by have := hL₀_deg1 u₀ hu₀; simp [h0] at this
        have := homogeneousComponent_top_ne_zero hu₀ne
        rwa [hL₀_deg1 u₀ hu₀] at this
      have hS₀_hom : ∀ m ∈ S₀, m.IsHomogeneous 1 := fun m hm =>
        isHomogeneous_mem_span_of_forall (fun ℓ hℓ => (hM₀_hom ℓ hℓ).1) hm
      have hfac_in_S₀ : ∀ k : Fin 5, ∀ u ∈ S.factors k, MvPolynomial.homogeneousComponent 1 u ∈ S₀ := by
        intro k u hu
        have hu1 := hfac_all_deg1 k u hu
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu1 with h0 | h1
        · rw [MvPolynomial.homogeneousComponent_eq_zero 1 u (by omega)]; exact S₀.zero_mem
        · have hperm := List.perm_cons_erase hu
          have hqk_mul : S.q k = u * ((S.factors k).erase u).prod := by
            rw [S.q_eq k, hperm.prod_eq, List.prod_cons]
          let w := ((S.factors k).erase u).prod
          have hw_ne : w ≠ 0 := fun hw0 => (hq_ne k).1 (by dsimp only [w] at hw0; rw [hqk_mul, hw0, mul_zero])
          have hqk_degD : (S.q k).totalDegree = D := by
            by_contra hne
            have hlt := lt_of_le_of_ne (Finset.le_sup (f := fun i : Fin 5 => (S.q i).totalDegree) (Finset.mem_univ k)) hne
            have h0' : Q D k = 0 := MvPolynomial.homogeneousComponent_eq_zero D (S.q k) hlt
            rw [hr_eq k] at h0'
            exact (smul_eq_zero.mp h0').elim (hr_ne k) hQD_ne
          have hw_deg : u.totalDegree + w.totalDegree = D := by
            rw [← totalDegree_mul_eq (hu_ne k u hu) hw_ne, ← hqk_mul, hqk_degD]
          have htop_k := homogeneousComponent_top_mul u w
          rw [← hqk_mul, hw_deg, h1] at htop_k
          have hQDk_eq : Q D k = MvPolynomial.C (r k * (r 0)⁻¹ * α₀) * M₀.prod := by
            rw [hr_eq k, ← show (r 0)⁻¹ • Q D 0 = Q D i_top from by
              rw [hr_eq 0, smul_smul, inv_mul_cancel₀ (hr_ne 0), one_smul]]
            rw [hQ0_top', smul_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
          have hu1_ne : MvPolynomial.homogeneousComponent 1 u ≠ 0 := by
            have := homogeneousComponent_top_ne_zero (hu_ne k u hu); rwa [h1] at this
          have hu1_prime : Prime (MvPolynomial.homogeneousComponent 1 u) :=
            mvPolynomial_prime_of_totalDegree_one ((MvPolynomial.homogeneousComponent_isHomogeneous 1 u).totalDegree hu1_ne)
          have hu1_dvd : MvPolynomial.homogeneousComponent 1 u ∣ M₀.prod := by
            have hcinv : (MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ : MvPolynomial (Fin 7) F) *
                MvPolynomial.C (r k * (r 0)⁻¹ * α₀) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (hr_ne k) (inv_ne_zero (hr_ne 0))) hα₀0),
                map_one]
            refine ⟨MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ * MvPolynomial.homogeneousComponent w.totalDegree w, ?_⟩
            calc M₀.prod = 1 * M₀.prod := (one_mul _).symm
              _ = MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ *
                    (MvPolynomial.C (r k * (r 0)⁻¹ * α₀) * M₀.prod) := by
                  rw [← hcinv, mul_assoc]
              _ = MvPolynomial.homogeneousComponent 1 u * (MvPolynomial.C (r k * (r 0)⁻¹ * α₀)⁻¹ *
                    MvPolynomial.homogeneousComponent w.totalDegree w) := by
                  change Q D k = _ at htop_k
                  rw [← hQDk_eq, htop_k, mul_left_comm]
          obtain ⟨ℓ, hℓM₀, hdvd_ℓ⟩ := prime_dvd_list_prod hu1_prime hu1_dvd
          have hℓ_prime : Prime ℓ :=
            mvPolynomial_prime_of_totalDegree_one ((hM₀_hom ℓ hℓM₀).1.totalDegree (hM₀_hom ℓ hℓM₀).2)
          obtain ⟨q', hq'⟩ := hdvd_ℓ
          rcases hℓ_prime.irreducible.isUnit_or_isUnit hq' with huu | hqu
          · exact absurd huu hu1_prime.not_isUnit
          · obtain ⟨c', _, hc'⟩ := isUnit_mvPolynomial_eq_C hqu
            have h_eq : MvPolynomial.homogeneousComponent 1 u = (c'⁻¹) • ℓ := by
              rw [hq', hc', Algebra.smul_def, MvPolynomial.algebraMap_eq]
              calc MvPolynomial.homogeneousComponent 1 u = (MvPolynomial.homogeneousComponent 1 u * MvPolynomial.C c') * MvPolynomial.C c'⁻¹ := by
                    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (fun hc0 => by
                      rw [hc', hc0, map_zero, mul_zero] at hq'; exact (hM₀_hom ℓ hℓM₀).2 hq'),
                      map_one, mul_one]
                _ = MvPolynomial.C c'⁻¹ * (MvPolynomial.homogeneousComponent 1 u * MvPolynomial.C c') := mul_comm _ _
            rw [h_eq]
            exact S₀.smul_mem _ (Submodule.subset_span hℓM₀)
      have hdim4 : 4 ≤ Module.finrank F S₀ := by
        by_contra hlt4
        have hdim3 : Module.finrank F S₀ ≤ 3 := by omega
        have : Module.Finite F S₀ := Module.Finite.span_of_finite F M₀.finite_toSet
        obtain ⟨b, hb_hom, hS₀_le⟩ := span_three_of_finrank_le_three S₀ hS₀_hom hdim3
        have horb5 : orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at horb ⊢
          rcases horb with rfl | rfl | rfl | rfl <;> simp
        obtain ⟨p, hp_orb, r', c', hdet⟩ := orbit_has_hessian_rank4 F orb horb5
        have hp_hom2 : p.IsHomogeneous 2 := by
          rw [orbitPolys_eq_orbitFun] at hp_orb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_orb
          rcases hp_orb with rfl | rfl | rfl | rfl <;> exact orbitFun_isHomogeneous_two orb _
        have hp_mem : p ∈ Submodule.span F (affineSet F (Fin 7) ∪
            { q | ∃ m₁ ∈ Submodule.span F (Set.range b), ∃ m₂ ∈ Submodule.span F (Set.range b), q = m₁ * m₂ }) := by
          have hp_c := hcomp p hp_orb
          have hp_map := Submodule.mem_map_of_mem
            (f := (MvPolynomial.homogeneousComponent (σ := Fin 7) (R := F) 2)) hp_c
          rw [Submodule.map_span, MvPolynomial.homogeneousComponent_eq_self hp_hom2] at hp_map
          refine Submodule.span_le.mpr ?_ hp_map
          rintro _ ⟨q, hq, rfl⟩
          rcases hq with haff | ⟨k, rfl⟩
          · have hq1 : q.totalDegree ≤ 1 := by
              rcases haff with ⟨c', rfl⟩ | ⟨i, rfl⟩ <;> simp
            rw [MvPolynomial.homogeneousComponent_eq_zero 2 q (by omega)]
            exact Submodule.zero_mem _
          · rw [S.q_eq k]
            have hq2 := (list_prod_affine_homogeneousComponent_two S₀ (S.factors k) (hfac_all_deg1 k) (hfac_in_S₀ k)).2.2
            refine Submodule.span_mono ?_ hq2
            rintro _ ⟨m₁, hm₁, m₂, hm₂, rfl⟩
            exact Or.inr ⟨m₁, hS₀_le hm₁, m₂, hS₀_le hm₂, rfl⟩
        exact hdet (submatrix_det_eq_zero_of_rank_lt (hessian2 p)
          (lt_of_le_of_lt (hessian2_rank_le_of_in_span_linear b hb_hom hp_mem) (by decide)) r' c')
      have hP_all_eq : ∀ k : Fin 5, P k = P 0 := by
        intro k
        obtain ⟨αk, hαk0, hLk_prod, _⟩ :=
          list_affine_filter_deg_one (S.factors k) (hu_ne k) (hfac_all_deg1 k)
        let Lk := (S.factors k).filter (fun u => decide (u.totalDegree = 1))
        have hLk_deg1 : ∀ u ∈ Lk, u.totalDegree = 1 :=
          fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
        have hP0_eq : P 0 = MvPolynomial.C ((r 0)⁻¹ * α₀) * L₀.prod := by
          dsimp only [P]; rw [S.q_eq 0, hL₀_prod, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
        have hPk_eq : P k = MvPolynomial.C ((r k)⁻¹ * αk) * Lk.prod := by
          dsimp only [P]; rw [S.q_eq k, hLk_prod, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
        exact affine_product_eq_of_diff_le_two (mul_ne_zero (inv_ne_zero (hr_ne 0)) hα₀0)
          (mul_ne_zero (inv_ne_zero (hr_ne k)) hαk0) hL₀_deg1 hLk_deg1 hP0_eq hPk_eq
          (by rw [hL₀_lenD]; exact hD3)
          (by rw [hL₀_lenD, hPk_top k, hPk_top 0]) (hP_diff k) hdim4
      have hdiff_bot : Submodule.span F (Set.range diff2) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨a, rfl⟩
        dsimp only [diff2]
        rw [hP_all_eq a.succ, sub_self, map_zero]
      have hdim_bot : Module.finrank F (Submodule.span F (Set.range (orbitFun F orb))) = 0 := by
        rw [hspan_diff2, hdiff_bot, finrank_bot]
      have horb5 : orb ∈ ([M2Orbit.orbit2, .orbit3a, .orbit3b, .orbit4, .orbit5] : List M2Orbit) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at horb ⊢
        rcases horb with rfl | rfl | rfl | rfl <;> simp
      have hdim_4 : Module.finrank F (Submodule.span F (Set.range (orbitFun F orb))) = 4 := by
        rw [finrank_span_eq_card (orbit_linearIndependent F h2 orb horb5), Fintype.card_fin]
      omega

/-- **Corollary E.14 (`C_∞ ≥ 6`)** across Orbits `2, 3b, 4, 5` for arbitrary-depth
    unbounded fan-in arithmetic circuits over EVERY field `F` with `(2 : F) ≠ 0`. -/
theorem orbit_e13_c_infty_ge_six :
    ∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      ∀ orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
        ∀ C : ArithCircuit F (Fin 7), C.computes (orbitPolys F orb) → 6 ≤ C.productCount := by
  intro F _ h2 orb horb C hC
  exact lemma_e13_arbitrary_depth F h2 orb horb C.productCount C.toCircuitSeq
    (C.toCircuitSeq_computes (orbitPolys F orb) hC)

end ArbitraryDepthE13

end UnboundedFanInM2
