import UnboundedFanInM2.Model

/-!
# Module 2: Topological Variable Elimination & Sub-Target Projection

Single-step algebraic pivot elimination (`ValidActiveSeq`, `eliminate_one_step`), the `d`-step induction
loop (`eliminate_loop`), and projection onto disjoint variables (`project_psi_of_state`, `project_psi_of_elimResult`),
applied to `Orbit 1` (`a_22 = 0`) of `M_2` over every field `F`.
-/

namespace UnboundedFanInM2

open Matrix Submodule Module BigOperators

/-! ## Section 3: Single-Step Topological Elimination -/

section TopologicalElimination

open Classical

private lemma algHom_vars_disjoint {F σ τ : Type*} [CommRing F] [DecidableEq σ] [DecidableEq τ]
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F) {p : MvPolynomial σ F} {e : τ}
    (h : ∀ i ∈ p.vars, e ∉ (φ (MvPolynomial.X i)).vars) :
    e ∉ (φ p).vars := by
  have hφ : φ = MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) := by
    ext i
    simp
  rw [hφ]
  exact vars_aeval_disjoint h

private lemma algHom_eq_self_of_vars {F σ : Type*} [CommRing F]
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F) {p : MvPolynomial σ F}
    (hv : ∀ i ∈ p.vars, φ (MvPolynomial.X i) = MvPolynomial.X i) :
    φ p = p := by
  have hφ : φ = MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) := by
    ext i
    simp
  rw [hφ]
  exact aeval_eq_self_of_vars hv

def activeVars {X₁ : Type*} (E : Finset X₁) (X₂ : Type*) : Set (X₁ ⊕ X₂) :=
  {v | match v with | Sum.inl j => j ∉ E | Sum.inr _ => True}

noncomputable def affineActive (F : Type*) [CommRing F] {X₁ : Type*} (E : Finset X₁) (X₂ : Type*) :
    Set (MvPolynomial (X₁ ⊕ X₂) F) :=
  insert (1 : MvPolynomial (X₁ ⊕ X₂) F) (MvPolynomial.X '' activeVars E X₂)

noncomputable def R_subring (F X₁ X₂ : Type*) [CommRing F] [DecidableEq X₁] [DecidableEq X₂] :
    Set (MvPolynomial (X₁ ⊕ X₂) F) :=
  {r | ∀ x : X₁, Sum.inl x ∉ r.vars}

structure ActiveSeqState (F : Type*) [Field F] {X₁ X₂ : Type*} (m : ℕ) where
  A : Finset (Fin m)
  E : Finset X₁
  q_cur : Fin m → MvPolynomial (X₁ ⊕ X₂) F
  factors_cur : Fin m → List (MvPolynomial (X₁ ⊕ X₂) F)

def ValidActiveSeq {F : Type*} [Field F] {X₁ X₂ : Type*} [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} (st : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m) : Prop :=
  (∀ k ∈ st.A, st.q_cur k = (st.factors_cur k).prod) ∧
  (∀ k ∈ st.A, st.q_cur k ≠ 0) ∧
  (∀ k ∈ st.A, ∀ u ∈ st.factors_cur k,
    u ∈ Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' {j : Fin m | j ∈ st.A ∧ j < k})) ∧
  (∀ k ∈ st.A, ∀ e ∈ st.E, Sum.inl e ∉ (st.q_cur k).vars)

lemma affineActive_vars_disjoint {F X₁ X₂ : Type*} [Field F] [DecidableEq X₁] [DecidableEq X₂]
    (E : Finset X₁) {e : X₁} (he : e ∈ E) :
    ∀ g ∈ affineActive F E X₂, Sum.inl e ∉ g.vars := by
  intro g hg
  rcases hg with rfl | ⟨v, hv, rfl⟩
  · simp
  · rw [MvPolynomial.vars_X, Finset.mem_singleton]
    intro hve
    cases v with
    | inl x =>
      have hxe : x = e := Sum.inl.inj hve.symm
      subst hxe
      exact hv he
    | inr y => cases hve

lemma affineSet_eq_affineActive_empty {F X₁ X₂ : Type*} [CommRing F] :
    affineSet F (X₁ ⊕ X₂) = affineActive F (∅ : Finset X₁) X₂ := by
  ext g
  simp only [affineSet, affineActive, Set.mem_insert_iff, Set.mem_range, Set.mem_image,
    activeVars, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨v, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨v, ?_, rfl⟩
      cases v <;> simp
  · rintro (rfl | ⟨v, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨v, rfl⟩

theorem initial_ValidActiveSeq {F X₁ X₂ : Type*} [Field F] [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} (S : CircuitSeq F (X₁ ⊕ X₂) m) :
    let A0 := Finset.univ.filter (fun k : Fin m => S.q k ≠ 0)
    let st0 : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m :=
      { A := A0, E := ∅, q_cur := S.q, factors_cur := S.factors }
    ValidActiveSeq st0 ∧
    (∀ k, k ∉ st0.A → ∃ u ∈ S.factors k, u = 0) ∧
    (∀ f, f ∈ Submodule.span F (affineSet F (X₁ ⊕ X₂) ∪ Set.range S.q) →
      f ∈ Submodule.span F (affineActive F st0.E X₂ ∪ st0.q_cur '' ↑st0.A)) := by
  intro A0 st0
  refine ⟨⟨fun k _ => S.q_eq k, fun k hk => (Finset.mem_filter.mp hk).2, ?_,
      fun _ _ _ he => by simp [st0] at he⟩, ?_, ?_⟩
  · intro k hk u hu
    have hu' := S.factors_mem k u hu
    rw [affineSet_eq_affineActive_empty (X₁ := X₁) (X₂ := X₂)] at hu'
    refine Submodule.span_le.mpr ?_ hu'
    intro g hg
    rcases hg with hg | ⟨j, hj, rfl⟩
    · exact Submodule.subset_span (Or.inl hg)
    · by_cases hqj : S.q j = 0
      · rw [hqj]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Or.inr ⟨j, ⟨by simp [st0, A0, hqj], hj⟩, rfl⟩)
  · intro k hk
    have hq0 : S.q k = 0 := by
      by_contra hne
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    rw [S.q_eq k, list_prod_eq_zero_iff] at hq0
    exact ⟨0, hq0, rfl⟩
  · intro f hf
    rw [affineSet_eq_affineActive_empty (X₁ := X₁) (X₂ := X₂)] at hf
    refine Submodule.span_le.mpr ?_ hf
    intro g hg
    rcases hg with hg | ⟨j, rfl⟩
    · exact Submodule.subset_span (Or.inl hg)
    · by_cases hqj : S.q j = 0
      · rw [hqj]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Or.inr ⟨j, by simp [st0, A0, hqj], rfl⟩)

/-- Single-step non-circular topological elimination (`eliminate_one_step`). -/
theorem eliminate_one_step {F X₁ X₂ : Type*} [Field F] [Fintype X₁] [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} (st : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m) (hval : ValidActiveSeq st)
    (hhas : ∃ k ∈ st.A, ∃ j : X₁, Sum.inl j ∈ (st.q_cur k).vars) :
    ∃ (i_min : Fin m) (j₀ : X₁)
      (τ : MvPolynomial (X₁ ⊕ X₂) F →ₐ[F] MvPolynomial (X₁ ⊕ X₂) F)
      (st' : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m),
      i_min ∈ st.A ∧ j₀ ∉ st.E ∧
      st'.E = insert j₀ st.E ∧
      st'.A = st.A.filter (fun k => τ (st.q_cur k) ≠ 0) ∧
      i_min ∉ st'.A ∧
      st'.A.card < st.A.card ∧
      st'.q_cur = (fun k => τ (st.q_cur k)) ∧
      st'.factors_cur = (fun k => (st.factors_cur k).map τ) ∧
      ValidActiveSeq st' ∧
      (∀ y : X₂, τ (MvPolynomial.X (Sum.inr y)) = MvPolynomial.X (Sum.inr y)) ∧
      (∀ x : X₁, x ≠ j₀ → τ (MvPolynomial.X (Sum.inl x)) = MvPolynomial.X (Sum.inl x)) ∧
      (∀ e ∈ st'.E, Sum.inl e ∉ (τ (MvPolynomial.X (Sum.inl j₀))).vars) ∧
      (τ (MvPolynomial.X (Sum.inl j₀)) ∈
        Submodule.span F (affineActive F st'.E X₂ ∪ R_subring F X₁ X₂)) ∧
      (∀ f ∈ Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' ↑st.A),
        τ f ∈ Submodule.span F (affineActive F st'.E X₂ ∪ st'.q_cur '' ↑st'.A)) ∧
      (∀ k ∈ st.A, k < i_min → τ (st.q_cur k) = st.q_cur k ∧ k ∈ st'.A) := by
  rcases hval with ⟨hq_eq, hq_ne, hfac_mem, hvars_disj⟩
  let S_has : Finset (Fin m) := st.A.filter (fun k => ∃ j : X₁, Sum.inl j ∈ (st.q_cur k).vars)
  have hS_ne : S_has.Nonempty := by
    obtain ⟨k, hk, j, hj⟩ := hhas
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, j, hj⟩⟩
  let i_min : Fin m := S_has.min' hS_ne
  have hi_mem_S : i_min ∈ S_has := Finset.min'_mem S_has hS_ne
  have hi_mem_A : i_min ∈ st.A := (Finset.mem_filter.mp hi_mem_S).1
  obtain ⟨j₀, hj₀_vars⟩ := (Finset.mem_filter.mp hi_mem_S).2
  have hj₀_notin : j₀ ∉ st.E := by
    intro hjE
    exact hvars_disj i_min hi_mem_A j₀ hjE hj₀_vars
  have hq_min_eq : st.q_cur i_min = (st.factors_cur i_min).prod := hq_eq i_min hi_mem_A
  rw [hq_min_eq] at hj₀_vars
  obtain ⟨u_kill, hu_kill_mem, hj₀_ukill⟩ := mem_vars_list_prod_exists hj₀_vars
  have hu_span := hfac_mem i_min hi_mem_A u_kill hu_kill_mem
  rw [Submodule.span_union, Submodule.mem_sup] at hu_span
  obtain ⟨a, ha, r_gate, hr_gate, har_eq⟩ := hu_span
  have hlt_min_R : ∀ j ∈ st.A, j < i_min → st.q_cur j ∈ R_subring F X₁ X₂ := by
    intro j hjA hjlt x hx
    have hj_not_S : j ∉ S_has := by
      intro hjS
      have hle := Finset.min'_le S_has j hjS
      exact not_le_of_gt hjlt hle
    simp only [S_has, Finset.mem_filter, not_and, not_exists] at hj_not_S
    exact hj_not_S hjA x hx
  have hr_gate_R : r_gate ∈ R_subring F X₁ X₂ := by
    intro x
    refine vars_mem_span_disjoint (fun g hg => ?_) hr_gate
    rcases hg with ⟨j, ⟨hjA, hjlt⟩, rfl⟩
    exact hlt_min_R j hjA hjlt x
  have ha_ins : a ∈ Submodule.span F
      (insert (MvPolynomial.X (Sum.inl j₀)) (affineActive F (insert j₀ st.E) X₂)) := by
    refine Submodule.span_mono ?_ ha
    intro g hg
    rcases hg with rfl | ⟨v, hv, rfl⟩
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · cases v with
      | inl x =>
        simp only [activeVars, Set.mem_ofPred_eq] at hv
        by_cases hxj : x = j₀
        · subst hxj; exact Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Sum.inl x, ?_, rfl⟩)
          simp [activeVars, hv, hxj]
      | inr y =>
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Sum.inr y, trivial, rfl⟩)
  obtain ⟨c, a_rest, ha_rest, ha_eq⟩ := Submodule.mem_span_insert.mp ha_ins
  let rest : MvPolynomial (X₁ ⊕ X₂) F := a_rest + r_gate
  have hu_kill_decomp : u_kill = c • MvPolynomial.X (Sum.inl j₀) + rest := by
    rw [← har_eq, ha_eq, add_assoc]
  have hj₀_notin_rest : Sum.inl j₀ ∉ rest.vars := by
    intro hmem
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset a_rest r_gate hmem) with ha' | hr'
    · exact vars_mem_span_disjoint
        (affineActive_vars_disjoint (insert j₀ st.E) (Finset.mem_insert_self j₀ st.E)) ha_rest ha'
    · exact hr_gate_R j₀ hr'
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul, zero_add] at hu_kill_decomp
    rw [hu_kill_decomp] at hj₀_ukill
    exact hj₀_notin_rest hj₀_ukill
  let τ : MvPolynomial (X₁ ⊕ X₂) F →ₐ[F] MvPolynomial (X₁ ⊕ X₂) F :=
    MvPolynomial.aeval (fun v => if v = Sum.inl j₀ then (-c⁻¹) • rest else MvPolynomial.X v)
  have hτ_inr : ∀ y : X₂, τ (MvPolynomial.X (Sum.inr y)) = MvPolynomial.X (Sum.inr y) := by
    intro y; simp [τ]
  have hτ_inl_ne : ∀ x : X₁, x ≠ j₀ → τ (MvPolynomial.X (Sum.inl x)) = MvPolynomial.X (Sum.inl x) := by
    intro x hne; simp [τ, hne]
  have hτ_inl_j₀ : τ (MvPolynomial.X (Sum.inl j₀)) = (-c⁻¹) • rest := by
    simp [τ]
  have hτ_rest : τ rest = rest := by
    refine aeval_eq_self_of_vars fun v hv => ?_
    have hvne : v ≠ Sum.inl j₀ := fun h => hj₀_notin_rest (h ▸ hv)
    simp [hvne]
  have hτ_ukill : τ u_kill = 0 := by
    rw [hu_kill_decomp, map_add, map_smul, hτ_inl_j₀, hτ_rest]
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hc_ne, neg_smul, one_smul, neg_add_cancel]
  have hτ_qmin : τ (st.q_cur i_min) = 0 := by
    rw [hq_min_eq, map_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨u_kill, hu_kill_mem, hτ_ukill⟩)
  let E' : Finset X₁ := insert j₀ st.E
  let q' : Fin m → MvPolynomial (X₁ ⊕ X₂) F := fun k => τ (st.q_cur k)
  let fac' : Fin m → List (MvPolynomial (X₁ ⊕ X₂) F) := fun k => (st.factors_cur k).map τ
  let A' : Finset (Fin m) := st.A.filter (fun k => q' k ≠ 0)
  let st' : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m :=
    { A := A', E := E', q_cur := q', factors_cur := fac' }
  have himin_notin : i_min ∉ st'.A := by
    simp [st', A', q', hτ_qmin]
  have hcard_lt : st'.A.card < st.A.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h => himin_notin (h ▸ hi_mem_A)⟩)
  have hlt_fixed : ∀ k ∈ st.A, k < i_min → τ (st.q_cur k) = st.q_cur k ∧ k ∈ st'.A := by
    intro k hkA hklt
    have hkR := hlt_min_R k hkA hklt
    have hτq : τ (st.q_cur k) = st.q_cur k := by
      refine aeval_eq_self_of_vars fun v hv => ?_
      have hvne : v ≠ Sum.inl j₀ := by
        intro h
        subst h
        exact hkR j₀ hv
      simp [hvne]
    exact ⟨hτq, Finset.mem_filter.mpr ⟨hkA, by simpa [q', hτq] using hq_ne k hkA⟩⟩
  have hrest_vars : ∀ e ∈ E', Sum.inl e ∉ rest.vars := by
    intro e he hmem
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset a_rest r_gate hmem) with ha' | hr'
    · exact vars_mem_span_disjoint (affineActive_vars_disjoint E' he) ha_rest ha'
    · exact hr_gate_R e hr'
  have hτj₀_vars : ∀ e ∈ E', Sum.inl e ∉ (τ (MvPolynomial.X (Sum.inl j₀))).vars := by
    intro e he hv
    rw [hτ_inl_j₀, Algebra.smul_def, MvPolynomial.algebraMap_eq] at hv
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul (MvPolynomial.C (-c⁻¹)) rest hv) with hc | hr
    · simp at hc
    · exact hrest_vars e he hr
  have hτj₀_span : τ (MvPolynomial.X (Sum.inl j₀)) ∈
      Submodule.span F (affineActive F E' X₂ ∪ R_subring F X₁ X₂) := by
    rw [hτ_inl_j₀]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact Submodule.span_mono Set.subset_union_left ha_rest
    · exact Submodule.subset_span (Or.inr hr_gate_R)
  have hfac'_mem : ∀ k ∈ st'.A, ∀ u' ∈ st'.factors_cur k,
      u' ∈ Submodule.span F (affineActive F st'.E X₂ ∪ st'.q_cur '' {j : Fin m | j ∈ st'.A ∧ j < k}) := by
    intro k hkA' u' hu'
    have hkA : k ∈ st.A := (Finset.mem_filter.mp hkA').1
    simp only [st', fac', List.mem_map] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    have huspan := hfac_mem k hkA u hu
    rcases lt_trichotomy k i_min with hk_lt | rfl | hk_gt
    · have hqk0 : st.q_cur k ≠ 0 := hq_ne k hkA
      rw [hq_eq k hkA] at hqk0
      have hu_vars_sub : u.vars ⊆ (st.q_cur k).vars := by
        rw [hq_eq k hkA]
        exact mem_vars_of_mem_list_prod hqk0 hu
      have hu_R : ∀ x : X₁, Sum.inl x ∉ u.vars := fun x hx =>
        hlt_min_R k hkA hk_lt x (hu_vars_sub hx)
      have hτu : τ u = u := aeval_eq_self_of_vars fun v hv => by
        have hvne : v ≠ Sum.inl j₀ := fun h => hu_R j₀ (h ▸ hv)
        simp [hvne]
      rw [hτu]
      let ρ : MvPolynomial (X₁ ⊕ X₂) F →ₐ[F] MvPolynomial (X₁ ⊕ X₂) F :=
        MvPolynomial.aeval (fun v => if v = Sum.inl j₀ then 0 else MvPolynomial.X v)
      have hρu : ρ u = u := aeval_eq_self_of_vars fun v hv => by
        have hvne : v ≠ Sum.inl j₀ := fun h => hu_R j₀ (h ▸ hv)
        simp [hvne]
      rw [← hρu]
      have himg : ∀ g ∈ affineActive F st.E X₂ ∪ st.q_cur '' {j : Fin m | j ∈ st.A ∧ j < k},
          ρ g ∈ Submodule.span F (affineActive F E' X₂ ∪ q' '' {j : Fin m | j ∈ A' ∧ j < k}) := by
        intro g hg
        rcases hg with (rfl | ⟨v, hv, rfl⟩) | ⟨j, ⟨hjA, hjk⟩, rfl⟩
        · simp only [map_one]
          exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
        · cases v with
          | inl x =>
            simp only [activeVars, Set.mem_ofPred_eq] at hv
            by_cases hxj : x = j₀
            · subst hxj; simp [ρ]
            · simp only [ρ, MvPolynomial.aeval_X, Sum.inl.injEq, hxj, ↓reduceIte]
              refine Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inl x, ?_, rfl⟩))
              simp [activeVars, E', hv, hxj]
          | inr y =>
            simp only [ρ, MvPolynomial.aeval_X]
            exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inr y, trivial, rfl⟩))
        · have hjlt : j < i_min := lt_trans hjk hk_lt
          have hj_R := hlt_min_R j hjA hjlt
          have hρq : ρ (st.q_cur j) = st.q_cur j := aeval_eq_self_of_vars fun v hv => by
            have hvne : v ≠ Sum.inl j₀ := fun h => hj_R j₀ (h ▸ hv)
            simp [hvne]
          obtain ⟨hτqj, hjA'⟩ := hlt_fixed j hjA hjlt
          rw [hρq, ← hτqj]
          exact Submodule.subset_span (Or.inr ⟨j, ⟨hjA', hjk⟩, rfl⟩)
      have hmap : ρ u ∈ Submodule.map ρ.toLinearMap
          (Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' {j : Fin m | j ∈ st.A ∧ j < k})) :=
        Submodule.mem_map_of_mem huspan
      rw [Submodule.map_span] at hmap
      refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨g, hg, rfl⟩
      exact himg g hg
    · exact absurd hkA' himin_notin
    · have himg : ∀ g ∈ affineActive F st.E X₂ ∪ st.q_cur '' {j : Fin m | j ∈ st.A ∧ j < k},
          τ g ∈ Submodule.span F (affineActive F E' X₂ ∪ q' '' {j : Fin m | j ∈ A' ∧ j < k}) := by
        intro g hg
        rcases hg with (rfl | ⟨v, hv, rfl⟩) | ⟨j, ⟨hjA, hjk⟩, rfl⟩
        · simp only [map_one]
          exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
        · cases v with
          | inl x =>
            simp only [activeVars, Set.mem_ofPred_eq] at hv
            by_cases hxj : x = j₀
            · subst hxj
              rw [hτ_inl_j₀]
              apply Submodule.smul_mem
              apply Submodule.add_mem
              · exact Submodule.span_mono Set.subset_union_left ha_rest
              · refine Submodule.span_mono ?_ hr_gate
                intro x hx
                rcases hx with ⟨j, ⟨hjA, hjlt⟩, rfl⟩
                obtain ⟨hτj, hjA'⟩ := hlt_fixed j hjA hjlt
                exact Or.inr ⟨j, ⟨hjA', lt_trans hjlt hk_gt⟩, hτj⟩
            · rw [hτ_inl_ne x hxj]
              refine Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inl x, ?_, rfl⟩))
              simp [activeVars, E', hv, hxj]
          | inr y =>
            rw [hτ_inr y]
            exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inr y, trivial, rfl⟩))
        · by_cases hjA' : j ∈ A'
          · exact Submodule.subset_span (Or.inr ⟨j, ⟨hjA', hjk⟩, rfl⟩)
          · have hq0 : q' j = 0 := by
              by_contra hne
              exact hjA' (Finset.mem_filter.mpr ⟨hjA, hne⟩)
            change q' j ∈ _
            rw [hq0]
            exact Submodule.zero_mem _
      have hmap : τ u ∈ Submodule.map τ.toLinearMap
          (Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' {j : Fin m | j ∈ st.A ∧ j < k})) :=
        Submodule.mem_map_of_mem huspan
      rw [Submodule.map_span] at hmap
      refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨g, hg, rfl⟩
      exact himg g hg
  have hvars_disj' : ∀ k ∈ st'.A, ∀ e ∈ st'.E, Sum.inl e ∉ (st'.q_cur k).vars := by
    intro k hkA' e heE'
    obtain ⟨kv, hkv⟩ := k
    induction kv using Nat.strong_induction_on with
    | ind kv ih =>
      have hk_eq : st'.q_cur ⟨kv, hkv⟩ = (st'.factors_cur ⟨kv, hkv⟩).prod := by
        simpa [st', q', fac', map_list_prod] using congrArg τ (hq_eq ⟨kv, hkv⟩ (Finset.mem_filter.mp hkA').1)
      rw [hk_eq]
      intro hmem
      obtain ⟨u, hu_mem, hu_var⟩ := mem_vars_list_prod_exists hmem
      have hu_span := hfac'_mem ⟨kv, hkv⟩ hkA' u hu_mem
      have hdisj : ∀ g ∈ affineActive F st'.E X₂ ∪
          st'.q_cur '' {j : Fin m | j ∈ st'.A ∧ j < ⟨kv, hkv⟩},
          Sum.inl e ∉ g.vars := by
        intro g hg
        rcases hg with hg | ⟨j, ⟨hjA', hjk⟩, rfl⟩
        · exact affineActive_vars_disjoint st'.E heE' g hg
        · exact ih j.val hjk j.isLt hjA'
      exact vars_mem_span_disjoint hdisj hu_span hu_var
  have hvalid' : ValidActiveSeq st' := by
    refine ⟨?_, ?_, hfac'_mem, hvars_disj'⟩
    · intro k hkA'
      simpa [st', q', fac', map_list_prod] using congrArg τ (hq_eq k (Finset.mem_filter.mp hkA').1)
    · intro k hkA'
      exact (Finset.mem_filter.mp hkA').2
  have htarget_map : ∀ f ∈ Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' ↑st.A),
      τ f ∈ Submodule.span F (affineActive F st'.E X₂ ∪ st'.q_cur '' ↑st'.A) := by
    intro f hf
    have himg : ∀ g ∈ affineActive F st.E X₂ ∪ st.q_cur '' ↑st.A,
        τ g ∈ Submodule.span F (affineActive F st'.E X₂ ∪ st'.q_cur '' ↑st'.A) := by
      intro g hg
      rcases hg with (rfl | ⟨v, hv, rfl⟩) | ⟨j, hjA, rfl⟩
      · simp only [map_one]
        exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
      · cases v with
        | inl x =>
          simp only [activeVars, Set.mem_ofPred_eq] at hv
          by_cases hxj : x = j₀
          · subst hxj
            rw [hτ_inl_j₀]
            apply Submodule.smul_mem
            apply Submodule.add_mem
            · exact Submodule.span_mono Set.subset_union_left ha_rest
            · refine Submodule.span_mono ?_ hr_gate
              intro y hy
              rcases hy with ⟨j, ⟨hjA, hjlt⟩, rfl⟩
              obtain ⟨hτj, hjA'⟩ := hlt_fixed j hjA hjlt
              exact Or.inr ⟨j, hjA', hτj⟩
          · rw [hτ_inl_ne x hxj]
            refine Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inl x, ?_, rfl⟩))
            simp [activeVars, st', E', hv, hxj]
        | inr y =>
          rw [hτ_inr y]
          exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inr y, trivial, rfl⟩))
      · by_cases hjA' : j ∈ st'.A
        · exact Submodule.subset_span (Or.inr ⟨j, hjA', rfl⟩)
        · have hq0 : st'.q_cur j = 0 := by
            by_contra hne
            exact hjA' (Finset.mem_filter.mpr ⟨hjA, hne⟩)
          change st'.q_cur j ∈ _
          rw [hq0]
          exact Submodule.zero_mem _
    have hmap : τ f ∈ Submodule.map τ.toLinearMap
        (Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' ↑st.A)) :=
      Submodule.mem_map_of_mem hf
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨g, hg, rfl⟩
    exact himg g hg
  exact ⟨i_min, j₀, τ, st', hi_mem_A, hj₀_notin, rfl, rfl, himin_notin, hcard_lt,
    rfl, rfl, hvalid', hτ_inr, hτ_inl_ne, hτj₀_vars, hτj₀_span, htarget_map, hlt_fixed⟩

structure ElimLoopResult (F X₁ X₂ : Type*) [Field F] [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} (S : CircuitSeq F (X₁ ⊕ X₂) m) (target : List (MvPolynomial (X₁ ⊕ X₂) F)) where
  st : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m
  σ : MvPolynomial (X₁ ⊕ X₂) F →ₐ[F] MvPolynomial (X₁ ⊕ X₂) F
  valid : ValidActiveSeq st
  q_eq : ∀ k, st.q_cur k = σ (S.q k)
  fac_eq : ∀ k, st.factors_cur k = (S.factors k).map σ
  killed_factor : ∀ k, k ∉ st.A → ∃ u ∈ S.factors k, σ u = 0
  fixes_X₂ : ∀ y : X₂, σ (MvPolynomial.X (Sum.inr y)) = MvPolynomial.X (Sum.inr y)
  fixes_compl : ∀ x ∉ st.E, σ (MvPolynomial.X (Sum.inl x)) = MvPolynomial.X (Sum.inl x)
  vars_E_disj : ∀ e ∈ st.E, ∀ v : X₁ ⊕ X₂, Sum.inl e ∉ (σ (MvPolynomial.X v)).vars
  inl_mem_span : ∀ x : X₁,
    σ (MvPolynomial.X (Sum.inl x)) ∈ Submodule.span F (affineActive F st.E X₂ ∪ R_subring F X₁ X₂)
  target_mem : ∀ f ∈ target,
    σ f ∈ Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' ↑st.A)
  card_add : st.A.card + st.E.card ≤ m

private lemma eliminate_loop_step {F X₁ X₂ : Type*} [Field F] [Fintype X₁] [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} {S : CircuitSeq F (X₁ ⊕ X₂) m} {target : List (MvPolynomial (X₁ ⊕ X₂) F)}
    (res : ElimLoopResult F X₁ X₂ S target)
    (hhas : ∃ k ∈ res.st.A, ∃ j : X₁, Sum.inl j ∈ (res.st.q_cur k).vars) :
    ∃ res' : ElimLoopResult F X₁ X₂ S target,
      res'.st.E.card = res.st.E.card + 1 ∧ res'.st.A.card < res.st.A.card := by
  obtain ⟨i_min, j₀, τ, st', hiA, hj₀_not, hE', hA', hi_not', hcard_lt,
        hq', hfac', hval', hτ_inr, hτ_inl_ne, hτj₀_vars, hτj₀_span,
        htarget_map, _⟩ := eliminate_one_step res.st res.valid hhas
  let σ' := τ.comp res.σ
  have hE'_card : st'.E.card = res.st.E.card + 1 := by
    rw [hE', Finset.card_insert_of_notMem hj₀_not]
  have hcard_add : st'.A.card + st'.E.card ≤ m := by
    have := res.card_add
    omega
  refine ⟨{
    st := st'
    σ := σ'
    valid := hval'
    q_eq := fun k => by
      dsimp only [σ']
      rw [AlgHom.comp_apply, hq']
      dsimp only
      rw [res.q_eq k]
    fac_eq := fun k => by
      simp only [σ', AlgHom.coe_comp, hfac', res.fac_eq k, List.map_map]
    killed_factor := by
      intro k hk
      by_cases hk0 : k ∈ res.st.A
      · have hq0 : τ (res.st.q_cur k) = 0 := by
          by_contra hne
          exact hk (by rw [hA']; exact Finset.mem_filter.mpr ⟨hk0, hne⟩)
        rw [res.q_eq k, S.q_eq k, map_list_prod, map_list_prod, List.map_map] at hq0
        change ((S.factors k).map σ').prod = 0 at hq0
        rw [list_prod_eq_zero_iff, List.mem_map] at hq0
        exact hq0
      · obtain ⟨u, hu, hsu⟩ := res.killed_factor k hk0
        exact ⟨u, hu, by dsimp only [σ']; rw [AlgHom.comp_apply, hsu, map_zero]⟩
    fixes_X₂ := fun y => by
      dsimp only [σ']
      rw [AlgHom.comp_apply, res.fixes_X₂ y, hτ_inr y]
    fixes_compl := fun x hx => by
      have hx0 : x ∉ res.st.E := fun h => hx (by rw [hE']; exact Finset.mem_insert_of_mem h)
      have hne : x ≠ j₀ := fun h => hx (by rw [hE', h]; exact Finset.mem_insert_self j₀ _)
      dsimp only [σ']
      rw [AlgHom.comp_apply, res.fixes_compl x hx0, hτ_inl_ne x hne]
    vars_E_disj := by
      intro e he v
      dsimp only [σ']
      rw [AlgHom.comp_apply]
      refine algHom_vars_disjoint τ fun w hw => ?_
      have hw_not_E : ∀ e0 ∈ res.st.E, w ≠ Sum.inl e0 := by
        intro e0 he0 hwe
        subst hwe
        exact res.vars_E_disj e0 he0 v hw
      cases w with
      | inl x =>
        by_cases hxj : x = j₀
        · subst hxj; exact hτj₀_vars e he
        · rw [hτ_inl_ne x hxj, MvPolynomial.vars_X, Finset.mem_singleton]
          intro heq
          have hxe : x = e := Sum.inl.inj heq.symm
          subst hxe
          rcases Finset.mem_insert.mp (by rw [← hE']; exact he) with rfl | hxE
          · exact hxj rfl
          · exact hw_not_E x hxE rfl
      | inr y =>
        rw [hτ_inr y, MvPolynomial.vars_X, Finset.mem_singleton]
        intro heq; cases heq
    inl_mem_span := by
      intro x
      dsimp only [σ']
      rw [AlgHom.comp_apply]
      have hsp := res.inl_mem_span x
      have himg : ∀ g ∈ affineActive F res.st.E X₂ ∪ R_subring F X₁ X₂,
          τ g ∈ Submodule.span F (affineActive F st'.E X₂ ∪ R_subring F X₁ X₂) := by
        intro g hg
        rcases hg with (rfl | ⟨v, hv, rfl⟩) | hr
        · rw [map_one]
          exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
        · cases v with
          | inl x' =>
            simp only [activeVars, Set.mem_ofPred_eq] at hv
            by_cases hxj : x' = j₀
            · subst hxj; exact hτj₀_span
            · rw [hτ_inl_ne x' hxj]
              refine Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inl x', ?_, rfl⟩))
              simp [activeVars, hE', hv, hxj]
          | inr y =>
            rw [hτ_inr y]
            exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨Sum.inr y, trivial, rfl⟩))
        · have hτr : τ g = g := algHom_eq_self_of_vars τ fun v hv => by
            cases v with
            | inl x' =>
              have hne : x' ≠ j₀ := fun h => hr j₀ (h ▸ hv)
              exact hτ_inl_ne x' hne
            | inr y => exact hτ_inr y
          rw [hτr]
          exact Submodule.subset_span (Or.inr hr)
      have hmap : τ (res.σ (MvPolynomial.X (Sum.inl x))) ∈
          Submodule.map τ.toLinearMap
            (Submodule.span F (affineActive F res.st.E X₂ ∪ R_subring F X₁ X₂)) :=
        Submodule.mem_map_of_mem hsp
      rw [Submodule.map_span] at hmap
      refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨g, hg, rfl⟩
      exact himg g hg
    target_mem := fun f hf => htarget_map _ (res.target_mem f hf)
    card_add := hcard_add
  }, hE'_card, hcard_lt⟩

theorem eliminate_loop {F X₁ X₂ : Type*} [Field F] [Fintype X₁] [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} (S : CircuitSeq F (X₁ ⊕ X₂) m) (target : List (MvPolynomial (X₁ ⊕ X₂) F))
    (hcomp : S.computes target) (steps : ℕ) :
    ∃ res : ElimLoopResult F X₁ X₂ S target,
      (res.st.E.card = steps ∧ res.st.A.card + steps ≤ m) ∨
      (res.st.E.card ≤ steps ∧ ∀ k ∈ res.st.A, ∀ x : X₁, Sum.inl x ∉ (res.st.q_cur k).vars) := by
  induction steps with
  | zero =>
    obtain ⟨hval, hkill, hspan⟩ := initial_ValidActiveSeq S
    let A0 := Finset.univ.filter (fun k : Fin m => S.q k ≠ 0)
    let st0 : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m :=
      { A := A0, E := ∅, q_cur := S.q, factors_cur := S.factors }
    refine ⟨{
      st := st0
      σ := AlgHom.id F _
      valid := hval
      q_eq := fun _ => rfl
      fac_eq := fun k => by simp only [st0, AlgHom.coe_id, List.map_id]
      killed_factor := hkill
      fixes_X₂ := fun _ => rfl
      fixes_compl := fun _ _ => rfl
      vars_E_disj := fun _ he => by simp only [st0, Finset.notMem_empty] at he
      inl_mem_span := fun x => Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _
        ⟨Sum.inl x, by simp only [st0, activeVars, Set.mem_ofPred_eq, Finset.notMem_empty,
          not_false_eq_true], rfl⟩))
      target_mem := fun f hf => hspan f (hcomp f hf)
      card_add := by
        change A0.card + (∅ : Finset X₁).card ≤ m
        rw [Finset.card_empty, add_zero]
        exact (Finset.card_le_univ A0).trans_eq (Fintype.card_fin m)
    }, Or.inl ⟨rfl, (Finset.card_le_univ A0).trans_eq (Fintype.card_fin m)⟩⟩
  | succ s ih =>
    obtain ⟨res, hbranch⟩ := ih
    rcases hbranch with ⟨hE, hAm⟩ | ⟨hE, hdone⟩
    · by_cases hhas : ∃ k ∈ res.st.A, ∃ j : X₁, Sum.inl j ∈ (res.st.q_cur k).vars
      · obtain ⟨res', hE'_card, hcard_lt⟩ := eliminate_loop_step res hhas
        have hE'_eq : res'.st.E.card = s + 1 := by omega
        have hA'_le : res'.st.A.card + (s + 1) ≤ m := by omega
        exact ⟨res', Or.inl ⟨hE'_eq, hA'_le⟩⟩
      · push Not at hhas
        exact ⟨res, Or.inr ⟨le_trans (le_of_eq hE) (Nat.le_succ s), hhas⟩⟩
    · exact ⟨res, Or.inr ⟨le_trans hE (Nat.le_succ s), hdone⟩⟩

theorem project_psi_of_state {F X₁ X₂ : Type*} [Field F] [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} (st : ActiveSeqState F (X₁ := X₁) (X₂ := X₂) m) (hval : ValidActiveSeq st)
    (σ : MvPolynomial (X₁ ⊕ X₂) F →ₐ[F] MvPolynomial (X₁ ⊕ X₂) F)
    (hfixes_X₂ : ∀ y : X₂, σ (MvPolynomial.X (Sum.inr y)) = MvPolynomial.X (Sum.inr y))
    (ψ : List (MvPolynomial X₂ F))
    (hψ_mem : ∀ g ∈ ψ, σ (MvPolynomial.rename Sum.inr g) ∈
      Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' ↑st.A)) :
    ∃ C' : ArithCircuit F X₂, C'.computes ψ ∧ C'.productCount = st.A.card := by
  let π₂ : MvPolynomial (X₁ ⊕ X₂) F →ₐ[F] MvPolynomial X₂ F :=
    MvPolynomial.aeval (fun v => match v with | Sum.inl _ => 0 | Sum.inr y => MvPolynomial.X y)
  have hπ₂_aff : ∀ g ∈ affineActive F st.E X₂,
      π₂ g ∈ Submodule.span F (affineSet F X₂) := by
    intro g hg
    rcases hg with rfl | ⟨v, _, rfl⟩
    · simp only [map_one]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · cases v with
      | inl _ => simp [π₂]
      | inr y =>
        simp only [π₂, MvPolynomial.aeval_X]
        exact X_mem_span_affineSet y
  let eA : Fin st.A.card ≃o st.A := st.A.orderIsoOfFin rfl
  let q' : Fin st.A.card → MvPolynomial X₂ F := fun i => π₂ (st.q_cur (eA i).1)
  let fac' : Fin st.A.card → List (MvPolynomial X₂ F) :=
    fun i => (st.factors_cur (eA i).1).map π₂
  have hq'_eq : ∀ i, q' i = (fac' i).prod := by
    intro i
    simpa [q', fac', map_list_prod] using congrArg π₂ (hval.1 (eA i).1 (eA i).2)
  have hfac'_mem : ∀ i u', u' ∈ fac' i →
      u' ∈ Submodule.span F (affineSet F X₂ ∪ {q' j | j < i}) := by
    intro i u' hu'
    simp only [fac', List.mem_map] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    have hus := hval.2.2.1 (eA i).1 (eA i).2 u hu
    have hmap : π₂ u ∈ Submodule.map π₂.toLinearMap
        (Submodule.span F (affineActive F st.E X₂ ∪
          st.q_cur '' {j : Fin m | j ∈ st.A ∧ j < (eA i).1})) :=
      Submodule.mem_map_of_mem hus
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with hg | ⟨j, ⟨hjA, hji⟩, rfl⟩
    · exact Submodule.span_mono Set.subset_union_left (hπ₂_aff g hg)
    · let j' : Fin st.A.card := eA.symm ⟨j, hjA⟩
      have hj'_lt : j' < i := by
        rw [← eA.lt_iff_lt]
        dsimp only [j']
        rw [eA.apply_symm_apply]
        exact hji
      refine Submodule.subset_span (Or.inr ?_)
      refine ⟨j', hj'_lt, ?_⟩
      dsimp only [q', j']
      rw [eA.apply_symm_apply]
      rfl
  let S' : CircuitSeq F X₂ st.A.card :=
    { q := q', factors := fac', q_eq := hq'_eq, factors_mem := hfac'_mem }
  have hS'_comp : S'.computes ψ := by
    intro g hg
    have hσ_ren : σ (MvPolynomial.rename Sum.inr g) = MvPolynomial.rename Sum.inr g := by
      have hid : σ.comp (MvPolynomial.rename Sum.inr) =
          MvPolynomial.rename Sum.inr := by
        ext y
        simp [hfixes_X₂ y]
      exact AlgHom.congr_fun hid g
    have hπ₂_ren : π₂ (MvPolynomial.rename Sum.inr g) = g := by
      dsimp only [π₂]
      rw [MvPolynomial.aeval_rename]
      change MvPolynomial.aeval MvPolynomial.X g = g
      exact MvPolynomial.aeval_X_left_apply g
    have hmem := hψ_mem g hg
    rw [hσ_ren] at hmem
    have hmap : π₂ (MvPolynomial.rename Sum.inr g) ∈ Submodule.map π₂.toLinearMap
        (Submodule.span F (affineActive F st.E X₂ ∪ st.q_cur '' ↑st.A)) :=
      Submodule.mem_map_of_mem hmem
    rw [hπ₂_ren, Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | ⟨j, hjA, rfl⟩
    · exact Submodule.span_mono Set.subset_union_left (hπ₂_aff x hx)
    · let j' : Fin st.A.card := eA.symm ⟨j, hjA⟩
      refine Submodule.subset_span (Or.inr ?_)
      refine ⟨j', ?_⟩
      dsimp only [S', q', j']
      rw [eA.apply_symm_apply]
      rfl
  obtain ⟨C', hC'p, hC'c⟩ := S'.toArithCircuit ψ hS'_comp
  exact ⟨C', hC'c, hC'p⟩

theorem project_psi_of_elimResult {F X₁ X₂ : Type*} [Field F] [DecidableEq X₁] [DecidableEq X₂]
    {m : ℕ} {S : CircuitSeq F (X₁ ⊕ X₂) m} {target : List (MvPolynomial (X₁ ⊕ X₂) F)}
    (res : ElimLoopResult F X₁ X₂ S target)
    (ψ : List (MvPolynomial X₂ F)) (hψ : ∀ g ∈ ψ, MvPolynomial.rename Sum.inr g ∈ target) :
    ∃ C' : ArithCircuit F X₂, C'.computes ψ ∧ C'.productCount = res.st.A.card :=
  project_psi_of_state res.st res.valid res.σ res.fixes_X₂ ψ
    (fun g hg => res.target_mem _ (hψ g hg))

end TopologicalElimination

end UnboundedFanInM2
