import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Module 1: Unbounded Fan-In Arithmetic Circuit Model

Formalization of `Definition A.1` (unbounded fan-in division-free arithmetic circuits, `ArithCircuit`)
and the bidirectional equivalence with sequential product normal form (`CircuitSeq`) over any `[CommRing F]`,
together with finite-dimensional division-algebra foundations (`FinDivAlg`, `zero_locus_subspace_dichotomy`,
`divAlg_no_rank1_combination`), accompanying the resolution of `C_∞(M_2) = 7` over every field `F`
(`arXiv:2611.23622v1`, Yuval Spiizer, *Partial Homogenization and the Structure of Optimal Algebraic Algorithms*).
-/

namespace UnboundedFanInM2

open Matrix Submodule Module BigOperators

/-! ## Section 0: Small Algebraic & List Helpers -/

section Helpers

lemma list_smul_sum {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (a : R) (l : List M) : a • l.sum = (l.map (a • ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [smul_add, ih]

lemma submodule_list_sum_mem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) {l : List M} (hl : ∀ x ∈ l, x ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.mem_cons] at hl ⊢
    exact S.add_mem (hl x (Or.inl rfl)) (ih fun y hy => hl y (Or.inr hy))

lemma algHom_map_C {F σ τ : Type*} [CommRing F]
    (f : MvPolynomial σ F →ₐ[F] MvPolynomial τ F) (c : F) :
    f (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

lemma list_prod_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] (l : List R) :
    l.prod = 0 ↔ (0 : R) ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, mul_eq_zero, List.mem_cons, ih]
    tauto

lemma list_prod_ne_zero {R : Type*} [CommRing R] [IsDomain R] {l : List R}
    (h : l.prod ≠ 0) : ∀ x ∈ l, x ≠ 0 := by
  intro x hx h0
  rw [h0] at hx
  exact h ((list_prod_eq_zero_iff l).mpr hx)

lemma vars_list_prod_subset {F σ : Type*} [Field F] [DecidableEq σ]
    (l : List (MvPolynomial σ F)) :
    l.prod.vars ⊆ l.foldr (fun p acc => p.vars ∪ acc) ∅ := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    intro x hx
    have hmul := MvPolynomial.vars_mul p ps.prod hx
    simp only [List.foldr_cons, Finset.mem_union] at hmul ⊢
    rcases hmul with hp | hps
    · exact Or.inl hp
    · exact Or.inr (ih hps)

lemma mem_vars_of_mem_list_prod {F σ : Type*} [Field F] [DecidableEq σ]
    {l : List (MvPolynomial σ F)} (hl : l.prod ≠ 0) {u : MvPolynomial σ F}
    (hu : u ∈ l) : u.vars ⊆ l.prod.vars := by
  induction l with
  | nil => cases hu
  | cons p ps ih =>
    simp only [List.prod_cons] at hl ⊢
    have hp0 : p ≠ 0 := left_ne_zero_of_mul hl
    have hps0 : ps.prod ≠ 0 := right_ne_zero_of_mul hl
    intro x hx
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, MvPolynomial.degreeOf_mul_eq hp0 hps0]
    rcases List.mem_cons.mp hu with rfl | hmem
    · rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hx
      omega
    · have := ih hps0 hmem hx
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at this
      omega

lemma mem_vars_list_prod_exists {F σ : Type*} [Field F] [DecidableEq σ]
    {l : List (MvPolynomial σ F)} {x : σ} (hx : x ∈ l.prod.vars) :
    ∃ u ∈ l, x ∈ u.vars := by
  induction l with
  | nil => simp at hx
  | cons p ps ih =>
    simp only [List.prod_cons] at hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul p ps.prod hx) with hp | hps
    · exact ⟨p, by simp, hp⟩
    · obtain ⟨u, hu, hxu⟩ := ih hps
      exact ⟨u, by simp [hu], hxu⟩

lemma aeval_congr_vars {F σ S : Type*} [CommRing F] [CommRing S] [Algebra F S]
    {g₁ g₂ : σ → S} {p : MvPolynomial σ F}
    (hv : ∀ i ∈ p.vars, g₁ i = g₂ i) :
    MvPolynomial.aeval g₁ p = MvPolynomial.aeval g₂ p := by
  simpa [MvPolynomial.aeval_eq_eval₂Hom] using
    MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => hv i hi) rfl

lemma aeval_eq_self_of_vars {F σ : Type*} [CommRing F]
    {g : σ → MvPolynomial σ F} {p : MvPolynomial σ F}
    (hv : ∀ i ∈ p.vars, g i = MvPolynomial.X i) :
    MvPolynomial.aeval g p = p := by
  simpa [MvPolynomial.aeval_X_left_apply] using
    (aeval_congr_vars (g₁ := g) (g₂ := MvPolynomial.X) hv)

lemma vars_aeval_disjoint {F σ τ : Type*} [CommRing F] [DecidableEq σ] [DecidableEq τ]
    {g : σ → MvPolynomial τ F} {p : MvPolynomial σ F} {e : τ}
    (h : ∀ i ∈ p.vars, e ∉ (g i).vars) :
    e ∉ (MvPolynomial.aeval g p).vars := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  intro he
  have hsum := MvPolynomial.vars_sum_subset p.support
    (fun d => MvPolynomial.aeval g (MvPolynomial.monomial d (p.coeff d))) he
  rw [Finset.mem_biUnion] at hsum
  obtain ⟨d, hd, hde⟩ := hsum
  rw [MvPolynomial.aeval_monomial] at hde
  have hmul := MvPolynomial.vars_mul (algebraMap F (MvPolynomial τ F) (p.coeff d))
    (d.prod fun i k => g i ^ k) hde
  rw [Finset.mem_union] at hmul
  rcases hmul with hc | hp
  · rw [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hc
    simp at hc
  · have hprod := MvPolynomial.vars_prod (s := d.support) (f := fun i => g i ^ d i) hp
    rw [Finset.mem_biUnion] at hprod
    obtain ⟨i, hi, hei⟩ := hprod
    have hpow := MvPolynomial.vars_pow (g i) (d i) hei
    have hiv : i ∈ p.vars := MvPolynomial.support_subset_vars_of_mem_support hd hi
    exact h i hiv hpow

lemma vars_mem_span_disjoint {F σ : Type*} [CommRing F] [DecidableEq σ]
    {s : Set (MvPolynomial σ F)} {e : σ}
    (hs : ∀ g ∈ s, e ∉ g.vars) {p : MvPolynomial σ F}
    (hp : p ∈ Submodule.span F s) : e ∉ p.vars := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    intro he
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset x y he) with hx' | hy'
    · exact hx hx'
    · exact hy hy'
  | smul a x _ hx =>
    intro he
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] at he
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul (MvPolynomial.C a) x he) with hc | hx'
    · simp at hc
    · exact hx hx'

lemma mem_span_list_rep {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {s : Set M} {x : M} (hx : x ∈ Submodule.span R s) :
    ∃ (l : List (R × s)), x = (l.map (fun p => p.1 • (p.2 : M))).sum := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨[(1, ⟨y, hy⟩)], by simp⟩
  | zero => exact ⟨[], by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨lx, rfl⟩ := hx
    obtain ⟨ly, rfl⟩ := hy
    exact ⟨lx ++ ly, by simp⟩
  | smul a x _ hx =>
    obtain ⟨lx, rfl⟩ := hx
    refine ⟨lx.map (fun p => (a * p.1, p.2)), ?_⟩
    rw [list_smul_sum, List.map_map]
    congr 1
    ext p
    simp [mul_smul]

lemma eq_C_add_sum_X_of_totalDegree_le_one {F σ : Type*} [CommRing F] [Fintype σ]
    [DecidableEq σ] {p : MvPolynomial σ F} (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (p.coeff 0) +
      ∑ x : σ, MvPolynomial.C (p.coeff (Finsupp.single x 1)) * MvPolynomial.X x := by
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, mul_ite, mul_one, mul_zero]
  by_cases hd0 : d = 0
  · subst hd0
    have hne : ∀ x : σ, Finsupp.single x 1 ≠ (0 : σ →₀ ℕ) := by
      intro x h
      have := congrArg (fun f => f x) h
      simp at this
    simp [hne]
  · simp only [ite_eq_right (Ne.symm hd0), zero_add]
    by_cases hsum : (d.sum fun _ e => e) = 1
    · have hex : ∃ x : σ, d = Finsupp.single x 1 := by
        have hne_supp : d.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          rw [Finsupp.support_eq_empty] at h
          exact hd0 h
        obtain ⟨x, hx⟩ := hne_supp
        have hdx_pos : 0 < d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        have hdx_le : d x ≤ 1 := by
          calc d x ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
            _ = 1 := hsum
        have hdx1 : d x = 1 := le_antisymm hdx_le hdx_pos
        refine ⟨x, Finsupp.ext fun y => ?_⟩
        by_cases hyx : y = x
        · subst hyx; simp [hdx1]
        · simp only [Finsupp.single_eq_of_ne hyx]
          by_contra hy0
          have hy_supp : y ∈ d.support := Finsupp.mem_support_iff.mpr hy0
          have hpair : d x + d y ≤ ∑ i ∈ d.support, d i := by
            have hsub : {x, y} ⊆ d.support := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have h2 : ∑ i ∈ ({x, y} : Finset σ), d i ≤ ∑ i ∈ d.support, d i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hyx)] at h2
            exact h2
          rw [Finsupp.sum] at hsum
          omega
      obtain ⟨x, rfl⟩ := hex
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        have hne : Finsupp.single y 1 ≠ Finsupp.single x 1 := by
          intro h
          have := congrArg (fun f => f y) h
          simp [hyx] at this
        simp [hne]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · have hnotin : d ∉ p.support := by
        intro hmem
        have hle := MvPolynomial.le_totalDegree hmem
        have hle1 : (d.sum fun _ e => e) ≤ 1 := le_trans hle hp
        have hne0 : (d.sum fun _ e => e) ≠ 0 := by
          intro hz
          apply hd0
          ext i
          by_contra hi
          have hi0 : d i ≠ 0 := by simpa using hi
          have his : i ∈ d.support := Finsupp.mem_support_iff.mpr hi0
          have hle_i : d i ≤ ∑ j ∈ d.support, d j :=
            Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) his
          rw [Finsupp.sum] at hz
          omega
        omega
      have hcoeff0 : p.coeff d = 0 := by
        simpa [MvPolynomial.mem_support_iff] using hnotin
      rw [hcoeff0]
      symm
      apply Finset.sum_eq_zero
      intro x _
      have hne : Finsupp.single x 1 ≠ d := by
        intro h
        subst h
        apply hsum
        simp
      simp [hne]

lemma totalDegree_le_one_of_mem_span_affine_const {F σ : Type*} [CommRing F]
    {S : Set (MvPolynomial σ F)}
    (hS : ∀ g ∈ S, g.totalDegree ≤ 1)
    {p : MvPolynomial σ F} (hp : p ∈ Submodule.span F S) :
    p.totalDegree ≤ 1 := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy =>
    exact (MvPolynomial.totalDegree_add x y).trans (max_le hx hy)
  | smul a x _ hx =>
    exact (MvPolynomial.totalDegree_smul_le a x).trans hx

end Helpers

/-! ## Section 1: Exact `Def A.1` Unbounded Fan-In Arithmetic Circuit & `CircuitSeq` Equivalence -/

section CircuitModel

/-- Gate types in an unbounded fan-in division-free arithmetic circuit (`Def A.1`). -/
inductive Gate (F V : Type*) where
  | var (v : V)
  | const (c : F)
  | sum (terms : List (F × ℕ))
  | prod (inputs : List ℕ)

/-- Direct gate dependencies (indices of child gates). -/
def Gate.deps {F V : Type*} : Gate F V → List ℕ
  | .var _ => []
  | .const _ => []
  | .sum terms => terms.map Prod.snd
  | .prod inputs => inputs

/-- Unbounded fan-in division-free arithmetic circuit DAG (`Def A.1`). -/
structure ArithCircuit (F V : Type*) [CommRing F] where
  numGates : ℕ
  gate : Fin numGates → Gate F V
  acyclic : ∀ (i : Fin numGates) (j : ℕ), j ∈ (gate i).deps → j < i.val
  outputs : List (Fin numGates)

/-- Recursive gate evaluation into `MvPolynomial V F`. -/
noncomputable def ArithCircuit.evalGateAt {F V : Type*} [CommRing F] (C : ArithCircuit F V) :
    (n : ℕ) → n < C.numGates → MvPolynomial V F
  | n, hn =>
    match C.gate ⟨n, hn⟩ with
    | .var v => MvPolynomial.X v
    | .const c => MvPolynomial.C c
    | .sum terms =>
        (terms.map fun p =>
          if h : p.2 < n then p.1 • C.evalGateAt p.2 (lt_trans h hn) else 0).sum
    | .prod inputs =>
        (inputs.map fun j =>
          if h : j < n then C.evalGateAt j (lt_trans h hn) else 0).prod
termination_by n _ => n

/-- Evaluation of gate `i : Fin C.numGates`. -/
noncomputable def ArithCircuit.evalGate {F V : Type*} [CommRing F] (C : ArithCircuit F V)
    (i : Fin C.numGates) : MvPolynomial V F :=
  C.evalGateAt i.val i.isLt

lemma ArithCircuit.evalGate_var {F V : Type*} [CommRing F] (C : ArithCircuit F V)
    {i : Fin C.numGates} {v : V} (hg : C.gate i = Gate.var v) :
    C.evalGate i = MvPolynomial.X v := by
  conv_lhs => unfold evalGate evalGateAt
  simp [hg]

lemma ArithCircuit.evalGate_const {F V : Type*} [CommRing F] (C : ArithCircuit F V)
    {i : Fin C.numGates} {c : F} (hg : C.gate i = Gate.const c) :
    C.evalGate i = MvPolynomial.C c := by
  conv_lhs => unfold evalGate evalGateAt
  simp [hg]

lemma ArithCircuit.evalGate_sum {F V : Type*} [CommRing F] (C : ArithCircuit F V)
    {i : Fin C.numGates} {terms : List (F × ℕ)} (hg : C.gate i = Gate.sum terms) :
    C.evalGate i = (terms.map fun p =>
      if h : p.2 < C.numGates then p.1 • C.evalGate ⟨p.2, h⟩ else 0).sum := by
  conv_lhs => unfold evalGate evalGateAt
  rw [hg]
  dsimp only
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hlt : p.2 < i.val := C.acyclic i p.2 (by rw [hg, Gate.deps]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hltN : p.2 < C.numGates := lt_trans hlt i.isLt
  simp only [dite_eq_left hlt, dite_eq_left hltN]
  rfl

lemma ArithCircuit.evalGate_prod {F V : Type*} [CommRing F] (C : ArithCircuit F V)
    {i : Fin C.numGates} {inputs : List ℕ} (hg : C.gate i = Gate.prod inputs) :
    C.evalGate i = (inputs.map fun j =>
      if h : j < C.numGates then C.evalGate ⟨j, h⟩ else 0).prod := by
  conv_lhs => unfold evalGate evalGateAt
  rw [hg]
  dsimp only
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hlt : j < i.val := C.acyclic i j (by rw [hg, Gate.deps]; exact hj)
  have hltN : j < C.numGates := lt_trans hlt i.isLt
  simp only [dite_eq_left hlt, dite_eq_left hltN]
  rfl

/-- Evaluated list of output polynomials of `C`. -/
noncomputable def ArithCircuit.evalOutputs {F V : Type*} [CommRing F] (C : ArithCircuit F V) :
    List (MvPolynomial V F) :=
  C.outputs.map C.evalGate

/-- `C` computes `target` iff its outputs equal `target`. -/
def ArithCircuit.computes {F V : Type*} [CommRing F] (C : ArithCircuit F V)
    (target : List (MvPolynomial V F)) : Prop :=
  C.evalOutputs = target

/-- Predicate testing whether a gate is a product gate. -/
def Gate.isProd {F V : Type*} : Gate F V → Bool
  | .prod _ => true
  | _ => false

/-- Ordered list of product gate indices in `C`. -/
def ArithCircuit.prodIndices {F V : Type*} [CommRing F] (C : ArithCircuit F V) :
    List (Fin C.numGates) :=
  (List.finRange C.numGates).filter (fun i => (C.gate i).isProd)

/-- Total number of product gates in `C` regardless of fan-in. -/
def ArithCircuit.productCount {F V : Type*} [CommRing F] (C : ArithCircuit F V) : ℕ :=
  C.prodIndices.length

/-- Affine generators `1` and `X v` in `MvPolynomial V F`. -/
noncomputable def affineSet (F V : Type*) [CommRing F] : Set (MvPolynomial V F) :=
  insert (1 : MvPolynomial V F) (Set.range MvPolynomial.X)

lemma C_mem_span_affineSet {F V : Type*} [CommRing F] (c : F) :
    (MvPolynomial.C c : MvPolynomial V F) ∈ Submodule.span F (affineSet F V) := by
  have h1 : (1 : MvPolynomial V F) ∈ Submodule.span F (affineSet F V) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hsmul : c • (1 : MvPolynomial V F) ∈ Submodule.span F (affineSet F V) :=
    Submodule.smul_mem _ c h1
  simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hsmul

lemma X_mem_span_affineSet {F V : Type*} [CommRing F] (v : V) :
    (MvPolynomial.X v : MvPolynomial V F) ∈ Submodule.span F (affineSet F V) :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)

/-- Sequential product-gate normal form (`CircuitSeq`) with `m` product gates. -/
structure CircuitSeq (F V : Type*) [CommRing F] (m : ℕ) where
  q : Fin m → MvPolynomial V F
  factors : Fin m → List (MvPolynomial V F)
  q_eq : ∀ i, q i = (factors i).prod
  factors_mem : ∀ i, ∀ u ∈ factors i,
    u ∈ Submodule.span F (affineSet F V ∪ {q j | j < i})

/-- `S` computes `target` iff every polynomial in `target` lies in the `F`-span of
    affine functions and the `m` product gates of `S`. -/
def CircuitSeq.computes {F V : Type*} [CommRing F] {m : ℕ} (S : CircuitSeq F V m)
    (target : List (MvPolynomial V F)) : Prop :=
  ∀ f ∈ target, f ∈ Submodule.span F (affineSet F V ∪ Set.range S.q)

section Equivalence

private lemma list_pairwise_lt_filter {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).Pairwise (· < ·) := by
  have hp : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij
  exact hp.filter p

private lemma prodIndices_strictMono {F V : Type*} [CommRing F] (C : ArithCircuit F V) :
    ∀ {a b : Fin C.productCount}, a < b → C.prodIndices[a] < C.prodIndices[b] := by
  intro a b hab
  have hpw := list_pairwise_lt_filter (n := C.numGates) (fun i => (C.gate i).isProd)
  rw [List.pairwise_iff_getElem] at hpw
  exact hpw a.val b.val a.isLt b.isLt hab

private lemma mem_prodIndices_iff {F V : Type*} [CommRing F] (C : ArithCircuit F V)
    (i : Fin C.numGates) : i ∈ C.prodIndices ↔ (C.gate i).isProd = true := by
  simp [ArithCircuit.prodIndices, List.mem_filter, List.mem_finRange]

/-- Forward direction: any `ArithCircuit` induces a `CircuitSeq` of size `C.productCount`. -/
noncomputable def ArithCircuit.toCircuitSeq {F V : Type*} [CommRing F]
    (C : ArithCircuit F V) : CircuitSeq F V C.productCount := by
  let q : Fin C.productCount → MvPolynomial V F :=
    fun j => C.evalGate (C.prodIndices[j])
  let factors : Fin C.productCount → List (MvPolynomial V F) :=
    fun j =>
      match C.gate (C.prodIndices[j]) with
      | .prod inputs =>
          inputs.map fun k => if hk : k < C.numGates then C.evalGate ⟨k, hk⟩ else 0
      | _ => []
  have hq_eq : ∀ j, q j = (factors j).prod := by
    intro j
    have hmem : C.prodIndices[j] ∈ C.prodIndices := List.getElem_mem j.isLt
    have his : (C.gate C.prodIndices[j]).isProd = true := (mem_prodIndices_iff C _).mp hmem
    cases hgate : C.gate C.prodIndices[j] with
    | var _ => rw [hgate] at his; simp [Gate.isProd] at his
    | const _ => rw [hgate] at his; simp [Gate.isProd] at his
    | sum _ => rw [hgate] at his; simp [Gate.isProd] at his
    | prod inputs =>
      simp only [q, factors, hgate]
      exact C.evalGate_prod hgate
  have heval_mem : ∀ (n : ℕ) (hn : n < C.numGates),
      C.evalGate ⟨n, hn⟩ ∈ Submodule.span F
        (affineSet F V ∪ {q j | (j : Fin C.productCount) (_ : (C.prodIndices[j]).val ≤ n)}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases hgate : C.gate ⟨n, hn⟩ with
      | var v =>
        rw [C.evalGate_var hgate]
        exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨v, rfl⟩))
      | const c =>
        rw [C.evalGate_const hgate]
        exact Submodule.span_mono Set.subset_union_left (C_mem_span_affineSet c)
      | sum terms =>
        rw [C.evalGate_sum hgate]
        apply submodule_list_sum_mem _
        intro u hu
        rw [List.mem_map] at hu
        obtain ⟨⟨c, k⟩, hck, rfl⟩ := hu
        have hklt : k < n := C.acyclic ⟨n, hn⟩ k (by rw [hgate, Gate.deps]; exact List.mem_map.mpr ⟨(c, k), hck, rfl⟩)
        have hkN : k < C.numGates := lt_trans hklt hn
        rw [dite_eq_left hkN]
        apply Submodule.smul_mem
        have hsub : affineSet F V ∪ {q j | (j : Fin C.productCount) (_ : (C.prodIndices[j]).val ≤ k)} ⊆
            affineSet F V ∪ {q j | (j : Fin C.productCount) (_ : (C.prodIndices[j]).val ≤ n)} := by
          intro x hx
          rcases hx with hx | ⟨j, hj, rfl⟩
          · exact Or.inl hx
          · exact Or.inr ⟨j, le_trans hj (le_of_lt hklt), rfl⟩
        exact Submodule.span_mono hsub (ih k hklt hkN)
      | prod inputs =>
        have hmem : (⟨n, hn⟩ : Fin C.numGates) ∈ C.prodIndices :=
          (mem_prodIndices_iff C _).mpr (by simp [hgate, Gate.isProd])
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := hmem
        refine Submodule.subset_span (Or.inr ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩)
        · simp [hidx_eq]
        · simp [q, hidx_eq]
  have hfac_mem : ∀ j u, u ∈ factors j →
      u ∈ Submodule.span F (affineSet F V ∪ {q j' | j' < j}) := by
    intro j u hu
    have hmem : C.prodIndices[j] ∈ C.prodIndices := List.getElem_mem j.isLt
    have his : (C.gate C.prodIndices[j]).isProd = true := (mem_prodIndices_iff C _).mp hmem
    cases hgate : C.gate C.prodIndices[j] with
    | var _ => rw [hgate] at his; simp [Gate.isProd] at his
    | const _ => rw [hgate] at his; simp [Gate.isProd] at his
    | sum _ => rw [hgate] at his; simp [Gate.isProd] at his
    | prod inputs =>
      simp only [factors, hgate, List.mem_map] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      have hklt : k < (C.prodIndices[j]).val := C.acyclic _ k (by rw [hgate, Gate.deps]; exact hk)
      have hkN : k < C.numGates := lt_trans hklt (C.prodIndices[j]).isLt
      rw [dite_eq_left hkN]
      have hspan := heval_mem k hkN
      refine Submodule.span_mono ?_ hspan
      intro x hx
      rcases hx with hx | ⟨j', hj', rfl⟩
      · exact Or.inl hx
      · refine Or.inr ⟨j', ?_, rfl⟩
        have hlt_val : (C.prodIndices[j']).val < (C.prodIndices[j]).val := lt_of_le_of_lt hj' hklt
        by_contra hnot
        have hle : j ≤ j' := le_of_not_gt hnot
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact lt_irrefl _ hlt_val
        · have := prodIndices_strictMono C hlt
          exact lt_asymm hlt_val this
  exact ⟨q, factors, hq_eq, hfac_mem⟩

theorem ArithCircuit.toCircuitSeq_computes {F V : Type*} [CommRing F]
    (C : ArithCircuit F V) (target : List (MvPolynomial V F)) (hc : C.computes target) :
    C.toCircuitSeq.computes target := by
  intro f hf
  rw [← hc] at hf
  rw [ArithCircuit.evalOutputs, List.mem_map] at hf
  obtain ⟨out, _, rfl⟩ := hf
  have hmem : ∀ (n : ℕ) (hn : n < C.numGates),
      C.evalGate ⟨n, hn⟩ ∈ Submodule.span F (affineSet F V ∪ Set.range C.toCircuitSeq.q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases hgate : C.gate ⟨n, hn⟩ with
      | var v =>
        rw [C.evalGate_var hgate]
        exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨v, rfl⟩))
      | const c =>
        rw [C.evalGate_const hgate]
        exact Submodule.span_mono Set.subset_union_left (C_mem_span_affineSet c)
      | sum terms =>
        rw [C.evalGate_sum hgate]
        apply submodule_list_sum_mem _
        intro u hu
        rw [List.mem_map] at hu
        obtain ⟨⟨c, k⟩, hck, rfl⟩ := hu
        have hklt : k < n := C.acyclic ⟨n, hn⟩ k (by rw [hgate, Gate.deps]; exact List.mem_map.mpr ⟨(c, k), hck, rfl⟩)
        have hkN : k < C.numGates := lt_trans hklt hn
        rw [dite_eq_left hkN]
        exact Submodule.smul_mem _ _ (ih k hklt hkN)
      | prod inputs =>
        have hmemP : (⟨n, hn⟩ : Fin C.numGates) ∈ C.prodIndices :=
          (mem_prodIndices_iff C _).mpr (by simp [hgate, Gate.isProd])
        rw [List.mem_iff_getElem] at hmemP
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := hmemP
        exact Submodule.subset_span (Or.inr ⟨⟨idx, hidx_lt⟩, by simp [ArithCircuit.toCircuitSeq, hidx_eq]⟩)
  exact hmem out.val out.isLt

/-- Renaming variables of an `ArithCircuit` preserves `productCount`. -/
@[reducible] def ArithCircuit.renameVars {F V₁ V₂ : Type*} [CommRing F]
    (C : ArithCircuit F V₁) (e : V₁ → V₂) : ArithCircuit F V₂ where
  numGates := C.numGates
  gate := fun i => match C.gate i with
    | .var v => .var (e v)
    | .const c => .const c
    | .sum terms => .sum terms
    | .prod inputs => .prod inputs
  acyclic := by
    intro i j hj
    cases hg : C.gate i <;> simp [hg, Gate.deps] at hj
    · exact C.acyclic i j (by simp [hg, Gate.deps, hj])
    · exact C.acyclic i j (by simp [hg, Gate.deps, hj])
  outputs := C.outputs

lemma ArithCircuit.renameVars_productCount {F V₁ V₂ : Type*} [CommRing F]
    (C : ArithCircuit F V₁) (e : V₁ → V₂) :
    (C.renameVars e).productCount = C.productCount := by
  unfold productCount prodIndices renameVars
  congr 1
  refine List.filter_congr fun i _ => ?_
  cases hg : C.gate i <;> simp [hg, Gate.isProd]

lemma ArithCircuit.renameVars_evalGate {F V₁ V₂ : Type*} [CommRing F]
    (C : ArithCircuit F V₁) (e : V₁ → V₂) (i : Fin C.numGates) :
    (C.renameVars e).evalGate i = MvPolynomial.rename e (C.evalGate i) := by
  obtain ⟨n, hn⟩ := i
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases hg : C.gate ⟨n, hn⟩ with
    | var v =>
      have hg' : (C.renameVars e).gate ⟨n, hn⟩ = Gate.var (e v) := by simp [renameVars, hg]
      rw [(C.renameVars e).evalGate_var hg', C.evalGate_var hg, MvPolynomial.rename_X]
    | const c =>
      have hg' : (C.renameVars e).gate ⟨n, hn⟩ = Gate.const c := by simp [renameVars, hg]
      rw [(C.renameVars e).evalGate_const hg', C.evalGate_const hg, MvPolynomial.rename_C]
    | sum terms =>
      have hg' : (C.renameVars e).gate ⟨n, hn⟩ = Gate.sum terms := by simp [renameVars, hg]
      rw [(C.renameVars e).evalGate_sum hg', C.evalGate_sum hg, map_list_sum]
      simp only [List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun ⟨c, k⟩ hck => ?_
      have hklt : k < n := C.acyclic ⟨n, hn⟩ k (by rw [hg, Gate.deps]; exact List.mem_map.mpr ⟨(c, k), hck, rfl⟩)
      have hkN : k < C.numGates := lt_trans hklt hn
      simp only [dite_eq_left hkN]
      simp only [Algebra.smul_def, map_mul,
        MvPolynomial.algebraMap_eq, MvPolynomial.rename_C, ih k hklt hkN]
    | prod inputs =>
      have hg' : (C.renameVars e).gate ⟨n, hn⟩ = Gate.prod inputs := by simp [renameVars, hg]
      rw [(C.renameVars e).evalGate_prod hg', C.evalGate_prod hg, map_list_prod]
      simp only [List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      have hklt : k < n := C.acyclic ⟨n, hn⟩ k (by rw [hg, Gate.deps]; exact hk)
      have hkN : k < C.numGates := lt_trans hklt hn
      simp only [dite_eq_left hkN]
      exact ih k hklt hkN

lemma ArithCircuit.renameVars_computes {F V₁ V₂ : Type*} [CommRing F]
    (C : ArithCircuit F V₁) (e : V₁ → V₂) {target : List (MvPolynomial V₁ F)}
    (hc : C.computes target) :
    (C.renameVars e).computes (target.map (MvPolynomial.rename e)) := by
  unfold computes evalOutputs at hc ⊢
  rw [← hc]
  change (C.outputs.map fun i => (C.renameVars e).evalGate i) =
    (C.outputs.map C.evalGate).map (MvPolynomial.rename e)
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  exact C.renameVars_evalGate e i

/-- Incremental DAG builder used to prove `CircuitSeq.toArithCircuit`. -/
structure CircuitBuilder (F V : Type*) [CommRing F] where
  gates : List (Gate F V)
  acyclic : ∀ (i : Fin gates.length) (j : ℕ), j ∈ (gates[i]).deps → j < i.val

@[reducible] def CircuitBuilder.toCircuit {F V : Type*} [CommRing F] (b : CircuitBuilder F V)
    (outs : List (Fin b.gates.length)) : ArithCircuit F V where
  numGates := b.gates.length
  gate := fun i => b.gates[i]
  acyclic := b.acyclic
  outputs := outs

noncomputable def CircuitBuilder.eval {F V : Type*} [CommRing F] (b : CircuitBuilder F V)
    (i : Fin b.gates.length) : MvPolynomial V F :=
  (b.toCircuit []).evalGate i

def CircuitBuilder.productCount {F V : Type*} [CommRing F] (b : CircuitBuilder F V) : ℕ :=
  (b.toCircuit []).productCount

def CircuitBuilder.append {F V : Type*} [CommRing F] (b : CircuitBuilder F V)
    (g : Gate F V) (hg : ∀ j ∈ g.deps, j < b.gates.length) :
    CircuitBuilder F V where
  gates := b.gates ++ [g]
  acyclic := by
    intro ⟨i, hi⟩ j hj
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · change j ∈ (b.gates ++ [g])[i].deps at hj
      rw [List.getElem_append_left hlt] at hj
      exact b.acyclic ⟨i, hlt⟩ j hj
    · change j ∈ (b.gates ++ [g])[b.gates.length].deps at hj
      have hget : (b.gates ++ [g])[b.gates.length] = g := by simp
      rw [hget] at hj
      exact hg j hj

lemma CircuitBuilder.append_eval_lt {F V : Type*} [CommRing F] (b : CircuitBuilder F V)
    (g : Gate F V) (hg : ∀ j ∈ g.deps, j < b.gates.length)
    (n : ℕ) (hn : n < b.gates.length) :
    (b.append g hg).eval ⟨n, by simp [append]; omega⟩ = b.eval ⟨n, hn⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let b' := b.append g hg
    have hn' : n < b'.gates.length := by simp [b', append]; omega
    have hgate : b'.gates[n] = b.gates[n] := List.getElem_append_left hn
    cases hk : b.gates[n] with
    | var v =>
      rw [eval, ArithCircuit.evalGate_var (C := b'.toCircuit []) (v := v) (by simp [hgate, hk]),
        eval, ArithCircuit.evalGate_var (C := b.toCircuit []) (v := v) (by simp [hk])]
    | const c =>
      rw [eval, ArithCircuit.evalGate_const (C := b'.toCircuit []) (c := c) (by simp [hgate, hk]),
        eval, ArithCircuit.evalGate_const (C := b.toCircuit []) (c := c) (by simp [hk])]
    | sum terms =>
      rw [eval, ArithCircuit.evalGate_sum (C := b'.toCircuit []) (terms := terms) (by simp [hgate, hk]),
        eval, ArithCircuit.evalGate_sum (C := b.toCircuit []) (terms := terms) (by simp [hk])]
      congr 1
      refine List.map_congr_left fun ⟨c, k⟩ hck => ?_
      have hklt : k < n := b.acyclic ⟨n, hn⟩ k
        (by change k ∈ b.gates[n].deps; rw [hk, Gate.deps]; exact List.mem_map.mpr ⟨(c, k), hck, rfl⟩)
      have hkN : k < b.gates.length := lt_trans hklt hn
      have hkN' : k < b'.gates.length := lt_trans hklt hn'
      simp only [toCircuit, dite_eq_left hkN, dite_eq_left hkN']
      congr 1
      exact ih k hklt hkN
    | prod inputs =>
      rw [eval, ArithCircuit.evalGate_prod (C := b'.toCircuit []) (inputs := inputs) (by simp [hgate, hk]),
        eval, ArithCircuit.evalGate_prod (C := b.toCircuit []) (inputs := inputs) (by simp [hk])]
      congr 1
      refine List.map_congr_left fun k hk_mem => ?_
      have hklt : k < n := b.acyclic ⟨n, hn⟩ k
        (by change k ∈ b.gates[n].deps; rw [hk, Gate.deps]; exact hk_mem)
      have hkN : k < b.gates.length := lt_trans hklt hn
      have hkN' : k < b'.gates.length := lt_trans hklt hn'
      simp only [toCircuit, dite_eq_left hkN, dite_eq_left hkN']
      exact ih k hklt hkN

lemma CircuitBuilder.append_eval_last {F V : Type*} [CommRing F] (b : CircuitBuilder F V)
    (g : Gate F V) (hg : ∀ j ∈ g.deps, j < b.gates.length) :
    (b.append g hg).eval ⟨b.gates.length, by simp [append]⟩ =
      match g with
      | .var v => MvPolynomial.X v
      | .const c => MvPolynomial.C c
      | .sum terms => (terms.map fun p =>
          if h : p.2 < b.gates.length then p.1 • b.eval ⟨p.2, h⟩ else 0).sum
      | .prod inputs => (inputs.map fun j =>
          if h : j < b.gates.length then b.eval ⟨j, h⟩ else 0).prod := by
  let b' := b.append g hg
  have hlen : b.gates.length < b'.gates.length := by simp [b', append]
  have hlast : b'.gates[b.gates.length]'hlen = g := by simp [b', append]
  cases g with
  | var v =>
    rw [eval]
    exact ArithCircuit.evalGate_var (C := b'.toCircuit []) (v := v) (by simp [hlast])
  | const c =>
    rw [eval]
    exact ArithCircuit.evalGate_const (C := b'.toCircuit []) (c := c) (by simp [hlast])
  | sum terms =>
    rw [eval, ArithCircuit.evalGate_sum (C := b'.toCircuit []) (terms := terms) (by simp [hlast])]
    congr 1
    refine List.map_congr_left fun ⟨c, k⟩ hck => ?_
    have hk : k < b.gates.length := hg k (by rw [Gate.deps]; exact List.mem_map.mpr ⟨(c, k), hck, rfl⟩)
    have hk' : k < b'.gates.length := by simp [b', append]; omega
    simp only [toCircuit, dite_eq_left hk, dite_eq_left hk']
    congr 1
    exact b.append_eval_lt (.sum terms) hg k hk
  | prod inputs =>
    rw [eval, ArithCircuit.evalGate_prod (C := b'.toCircuit []) (inputs := inputs) (by simp [hlast])]
    congr 1
    refine List.map_congr_left fun k hk_mem => ?_
    have hk : k < b.gates.length := hg k (by rw [Gate.deps]; exact hk_mem)
    have hk' : k < b'.gates.length := by simp [b', append]; omega
    simp only [toCircuit, dite_eq_left hk, dite_eq_left hk']
    exact b.append_eval_lt (.prod inputs) hg k hk

lemma CircuitBuilder.append_productCount {F V : Type*} [CommRing F] (b : CircuitBuilder F V)
    (g : Gate F V) (hg : ∀ j ∈ g.deps, j < b.gates.length) :
    (b.append g hg).productCount =
      b.productCount + (if g.isProd then 1 else 0) := by
  unfold productCount ArithCircuit.productCount ArithCircuit.prodIndices toCircuit append
  dsimp only
  have hfin : List.finRange (b.gates ++ [g]).length =
      (List.finRange b.gates.length).map (Fin.castLE (by simp)) ++
        [⟨b.gates.length, by simp⟩] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_finRange, List.length_append, List.length_singleton] at hi1 hi2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hlt | rfl
      · rw [List.getElem_append_left (by simp [hlt])]
        simp
      · simp
  rw [hfin, List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 1
  · congr 1
    refine List.filter_congr fun i _ => ?_
    dsimp only [Function.comp_def]
    simp [List.getElem_append_left i.isLt]
  · simp only [List.filter_cons, List.filter_nil]
    cases hgp : g.isProd <;> simp [hgp]

structure BuilderExt {F V : Type*} [CommRing F] (b b' : CircuitBuilder F V) : Type where
  le_len : b.gates.length ≤ b'.gates.length
  preserves : ∀ (i : Fin b.gates.length),
    b'.eval ⟨i.val, lt_of_lt_of_le i.isLt le_len⟩ = b.eval i

def BuilderExt.refl {F V : Type*} [CommRing F] (b : CircuitBuilder F V) :
    BuilderExt b b where
  le_len := le_rfl
  preserves _ := rfl

def BuilderExt.trans {F V : Type*} [CommRing F] {b₁ b₂ b₃ : CircuitBuilder F V}
    (h12 : BuilderExt b₁ b₂) (h23 : BuilderExt b₂ b₃) : BuilderExt b₁ b₃ where
  le_len := le_trans h12.le_len h23.le_len
  preserves i := by
    rw [h23.preserves ⟨i.val, lt_of_lt_of_le i.isLt h12.le_len⟩, h12.preserves i]

def BuilderExt.append {F V : Type*} [CommRing F] (b : CircuitBuilder F V)
    (g : Gate F V) (hg : ∀ j ∈ g.deps, j < b.gates.length) :
    BuilderExt b (b.append g hg) where
  le_len := by simp [CircuitBuilder.append]
  preserves i := b.append_eval_lt g hg i.val i.isLt

private noncomputable def evalTag {F V : Type*} [CommRing F] {k : ℕ}
    (q_fn : Fin k → MvPolynomial V F) : Unit ⊕ V ⊕ Fin k → MvPolynomial V F
  | .inl () => 1
  | .inr (.inl v) => MvPolynomial.X v
  | .inr (.inr j) => q_fn j

private lemma extract_tag_rep {F V : Type*} [CommRing F] {k : ℕ}
    (q_fn : Fin k → MvPolynomial V F) {u : MvPolynomial V F}
    (hu : u ∈ Submodule.span F (affineSet F V ∪ Set.range q_fn)) :
    ∃ l : List (F × (Unit ⊕ V ⊕ Fin k)),
      u = (l.map fun p => p.1 • evalTag q_fn p.2).sum := by
  obtain ⟨l, rfl⟩ := mem_span_list_rep hu
  have hmap : ∀ x : ↥(affineSet F V ∪ Set.range q_fn),
      ∃ t : Unit ⊕ V ⊕ Fin k, evalTag q_fn t = x.1 := by
    rintro ⟨y, hy⟩
    rcases hy with (rfl | ⟨v, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr (.inl v), rfl⟩
    · exact ⟨.inr (.inr j), rfl⟩
  choose tag htag using hmap
  refine ⟨l.map (fun p => (p.1, tag p.2)), ?_⟩
  simp [List.map_map, Function.comp_def, htag]

private noncomputable def compileTerms {F V : Type*} [CommRing F] {k : ℕ}
    (b : CircuitBuilder F V) (prodIdx : Fin k → Fin b.gates.length)
    (q_fn : Fin k → MvPolynomial V F)
    (hq : ∀ j : Fin k, b.eval (prodIdx j) = q_fn j)
    (terms : List (F × (Unit ⊕ V ⊕ Fin k))) :
    Σ' (b' : CircuitBuilder F V), BuilderExt b b' ×
      { sumTerms : List (F × ℕ) //
        b'.productCount = b.productCount ∧
        (∀ p ∈ sumTerms, p.2 < b'.gates.length) ∧
        (sumTerms.map fun p =>
          if h : p.2 < b'.gates.length then p.1 • b'.eval ⟨p.2, h⟩ else 0).sum =
        (terms.map fun p => p.1 • evalTag q_fn p.2).sum } :=
  match terms with
  | [] => ⟨b, BuilderExt.refl b, ⟨[], rfl, by simp, by simp⟩⟩
  | (c, t) :: rest =>
    match t with
    | .inl () =>
      let b1 := b.append (Gate.const 1) (by simp [Gate.deps])
      let ext1 := BuilderExt.append b (Gate.const 1) (by simp [Gate.deps])
      let idx1 : Fin b1.gates.length := ⟨b.gates.length, by simp [b1, CircuitBuilder.append]⟩
      let hpc1 : b1.productCount = b.productCount := by
        simpa [b1, Gate.isProd] using b.append_productCount (Gate.const 1) (by simp [Gate.deps])
      let hev1 : b1.eval idx1 = 1 := by
        simpa [b1, idx1] using b.append_eval_last (Gate.const 1) (by simp [Gate.deps])
      let prodIdx1 : Fin k → Fin b1.gates.length :=
        fun j => ⟨(prodIdx j).val, lt_of_lt_of_le (prodIdx j).isLt ext1.le_len⟩
      have hq1 : ∀ j : Fin k, b1.eval (prodIdx1 j) = q_fn j := fun j => by
        rw [ext1.preserves, hq j]
      let recRes := compileTerms b1 prodIdx1 q_fn hq1 rest
      let b2 := recRes.1
      let ext12 := recRes.2.1
      let sumRest := recRes.2.2.1
      ⟨b2, BuilderExt.trans ext1 ext12,
        ⟨(c, idx1.val) :: sumRest,
          by
            dsimp only [b2]
            rw [recRes.2.2.2.1, hpc1],
          by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact lt_of_lt_of_le idx1.isLt ext12.le_len
            · exact recRes.2.2.2.2.1 p hp',
          by
            have hidx1_lt : idx1.val < b2.gates.length := lt_of_lt_of_le idx1.isLt ext12.le_len
            simp only [List.map_cons, List.sum_cons, dite_eq_left hidx1_lt]
            dsimp only [b2, ext12]
            rw [recRes.2.1.preserves idx1, hev1, recRes.2.2.2.2.2]
            rfl⟩⟩
    | .inr (.inl v) =>
      let b1 := b.append (Gate.var v) (by simp [Gate.deps])
      let ext1 := BuilderExt.append b (Gate.var v) (by simp [Gate.deps])
      let idx1 : Fin b1.gates.length := ⟨b.gates.length, by simp [b1, CircuitBuilder.append]⟩
      let hpc1 : b1.productCount = b.productCount := by
        simpa [b1, Gate.isProd] using b.append_productCount (Gate.var v) (by simp [Gate.deps])
      let hev1 : b1.eval idx1 = MvPolynomial.X v := by
        simpa [b1, idx1] using b.append_eval_last (Gate.var v) (by simp [Gate.deps])
      let prodIdx1 : Fin k → Fin b1.gates.length :=
        fun j => ⟨(prodIdx j).val, lt_of_lt_of_le (prodIdx j).isLt ext1.le_len⟩
      have hq1 : ∀ j : Fin k, b1.eval (prodIdx1 j) = q_fn j := fun j => by
        rw [ext1.preserves, hq j]
      let recRes := compileTerms b1 prodIdx1 q_fn hq1 rest
      let b2 := recRes.1
      let ext12 := recRes.2.1
      let sumRest := recRes.2.2.1
      ⟨b2, BuilderExt.trans ext1 ext12,
        ⟨(c, idx1.val) :: sumRest,
          by
            dsimp only [b2]
            rw [recRes.2.2.2.1, hpc1],
          by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact lt_of_lt_of_le idx1.isLt ext12.le_len
            · exact recRes.2.2.2.2.1 p hp',
          by
            have hidx1_lt : idx1.val < b2.gates.length := lt_of_lt_of_le idx1.isLt ext12.le_len
            simp only [List.map_cons, List.sum_cons, dite_eq_left hidx1_lt]
            dsimp only [b2, ext12]
            rw [recRes.2.1.preserves idx1, hev1, recRes.2.2.2.2.2]
            rfl⟩⟩
    | .inr (.inr j) =>
      let recRes := compileTerms b prodIdx q_fn hq rest
      let b2 := recRes.1
      let ext02 := recRes.2.1
      let sumRest := recRes.2.2.1
      ⟨b2, ext02,
        ⟨(c, (prodIdx j).val) :: sumRest,
          recRes.2.2.2.1,
          by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact lt_of_lt_of_le (prodIdx j).isLt ext02.le_len
            · exact recRes.2.2.2.2.1 p hp',
          by
            have hj_lt : (prodIdx j).val < b2.gates.length := lt_of_lt_of_le (prodIdx j).isLt ext02.le_len
            simp only [List.map_cons, List.sum_cons, dite_eq_left hj_lt]
            dsimp only [b2, ext02]
            rw [recRes.2.1.preserves (prodIdx j), hq j, recRes.2.2.2.2.2]
            rfl⟩⟩

private noncomputable def compileOne {F V : Type*} [CommRing F] {k : ℕ}
    (b : CircuitBuilder F V) (prodIdx : Fin k → Fin b.gates.length)
    (q_fn : Fin k → MvPolynomial V F)
    (hq : ∀ j : Fin k, b.eval (prodIdx j) = q_fn j)
    (u : MvPolynomial V F)
    (hu : u ∈ Submodule.span F (affineSet F V ∪ Set.range q_fn)) :
    Σ' (b' : CircuitBuilder F V), BuilderExt b b' ×
      { idx : Fin b'.gates.length // b'.productCount = b.productCount ∧ b'.eval idx = u } := by
  let terms := Classical.choose (extract_tag_rep q_fn hu)
  have hterms : u = (terms.map fun p => p.1 • evalTag q_fn p.2).sum :=
    Classical.choose_spec (extract_tag_rep q_fn hu)
  let ct := compileTerms b prodIdx q_fn hq terms
  let b1 := ct.1
  let sumTerms := ct.2.2.1
  have hdeps : ∀ j ∈ (Gate.sum (F := F) (V := V) sumTerms).deps, j < b1.gates.length := by
    intro j hj
    rw [Gate.deps, List.mem_map] at hj
    obtain ⟨p, hp, rfl⟩ := hj
    exact ct.2.2.2.2.1 p hp
  let b2 := b1.append (Gate.sum sumTerms) hdeps
  let ext12 := BuilderExt.append b1 (Gate.sum sumTerms) hdeps
  let idx : Fin b2.gates.length := ⟨b1.gates.length, by simp [b2, CircuitBuilder.append]⟩
  refine ⟨b2, BuilderExt.trans ct.2.1 ext12, ⟨idx, ?_, ?_⟩⟩
  · dsimp only [b2, b1]
    rw [ct.1.append_productCount (Gate.sum sumTerms) hdeps, ct.2.2.2.1]
    simp [Gate.isProd]
  · have hev := b1.append_eval_last (Gate.sum sumTerms) hdeps
    change b2.eval idx = _ at hev
    rw [hev]
    dsimp only [b1]
    rw [ct.2.2.2.2.2, ← hterms]

private noncomputable def compileList {F V : Type*} [CommRing F] {k : ℕ}
    (b : CircuitBuilder F V) (prodIdx : Fin k → Fin b.gates.length)
    (q_fn : Fin k → MvPolynomial V F)
    (hq : ∀ j : Fin k, b.eval (prodIdx j) = q_fn j)
    (us : List (MvPolynomial V F))
    (hus : ∀ u ∈ us, u ∈ Submodule.span F (affineSet F V ∪ Set.range q_fn)) :
    Σ' (b' : CircuitBuilder F V), BuilderExt b b' ×
      { idxs : List (Fin b'.gates.length) //
        b'.productCount = b.productCount ∧ idxs.map b'.eval = us } :=
  match us with
  | [] => ⟨b, BuilderExt.refl b, ⟨[], rfl, rfl⟩⟩
  | u :: rest =>
    let res1 := compileOne b prodIdx q_fn hq u (hus u (by simp))
    let b1 := res1.1
    let ext1 := res1.2.1
    let idx1 := res1.2.2.1
    let prodIdx1 : Fin k → Fin b1.gates.length :=
      fun j => ⟨(prodIdx j).val, lt_of_lt_of_le (prodIdx j).isLt ext1.le_len⟩
    have hq1 : ∀ j : Fin k, b1.eval (prodIdx1 j) = q_fn j := fun j => by
      dsimp only [b1, prodIdx1]
      rw [ext1.preserves, hq j]
    let res2 := compileList b1 prodIdx1 q_fn hq1 rest (fun x hx => hus x (by simp [hx]))
    let b2 := res2.1
    let ext12 := res2.2.1
    let idxs2 := res2.2.2.1
    let idx1_2 : Fin b2.gates.length := ⟨idx1.val, lt_of_lt_of_le idx1.isLt ext12.le_len⟩
    ⟨b2, BuilderExt.trans ext1 ext12,
      ⟨idx1_2 :: idxs2,
        by
          dsimp only [b2, b1]
          rw [res2.2.2.2.1, res1.2.2.2.1],
        by
          simp only [List.map_cons]
          dsimp only [b2, b1, idx1_2, ext12]
          rw [res2.2.1.preserves idx1, res1.2.2.2.2, res2.2.2.2.2]⟩⟩

private noncomputable def buildSeqStages {F V : Type*} [CommRing F] {m : ℕ}
    (S : CircuitSeq F V m) : (k : ℕ) → (hk : k ≤ m) →
    Σ' (b : CircuitBuilder F V) (prodIdx : Fin k → Fin b.gates.length),
      b.productCount = k ∧
      (∀ j : Fin k, b.eval (prodIdx j) = S.q ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
  | 0, _ =>
    ⟨⟨[], fun i => Fin.elim0 i⟩, Fin.elim0,
      by simp [CircuitBuilder.productCount, ArithCircuit.productCount, ArithCircuit.prodIndices, CircuitBuilder.toCircuit],
      fun j => Fin.elim0 j⟩
  | k + 1, hk =>
    let prev := buildSeqStages S k (Nat.le_of_lt hk)
    let b0 := prev.1
    let prodIdx0 := prev.2.1
    let iCur : Fin m := ⟨k, hk⟩
    let q_fn : Fin k → MvPolynomial V F := fun j => S.q ⟨j.val, lt_trans j.isLt hk⟩
    have hus : ∀ u ∈ S.factors iCur,
        u ∈ Submodule.span F (affineSet F V ∪ Set.range q_fn) := by
      intro u hu
      refine Submodule.span_mono ?_ (S.factors_mem iCur u hu)
      intro x hx
      rcases hx with hx | ⟨j, hj, rfl⟩
      · exact Or.inl hx
      · exact Or.inr ⟨⟨j.val, hj⟩, rfl⟩
    let resFac := compileList b0 prodIdx0 q_fn prev.2.2.2 (S.factors iCur) hus
    let b1 := resFac.1
    let idxs := resFac.2.2.1
    let inputNats := idxs.map Fin.val
    have hdeps : ∀ j ∈ (Gate.prod (F := F) (V := V) inputNats).deps, j < b1.gates.length := by
      intro j hj
      rw [Gate.deps, List.mem_map] at hj
      obtain ⟨idx, _, rfl⟩ := hj
      exact idx.isLt
    let b2 := b1.append (Gate.prod inputNats) hdeps
    let ext12 := BuilderExt.append b1 (Gate.prod inputNats) hdeps
    let ext02 := BuilderExt.trans resFac.2.1 ext12
    let lastIdx : Fin b2.gates.length := ⟨b1.gates.length, by simp [b2, CircuitBuilder.append]⟩
    have hpc2 : b2.productCount = k + 1 := by
      dsimp only [b2, b1, b0]
      rw [resFac.1.append_productCount (Gate.prod inputNats) hdeps, resFac.2.2.2.1, prev.2.2.1]
      simp [Gate.isProd]
    have hev_last : b2.eval lastIdx = S.q iCur := by
      have hev := b1.append_eval_last (Gate.prod inputNats) hdeps
      change b2.eval lastIdx = _ at hev
      rw [hev]
      dsimp only [inputNats]
      simp only [List.map_map, Function.comp_def]
      have hmap : (idxs.map (fun idx =>
          if h : idx.val < b1.gates.length then b1.eval ⟨idx.val, h⟩ else 0)) =
          idxs.map b1.eval := by
        refine List.map_congr_left fun idx _ => ?_
        have hlt : idx.val < b1.gates.length := idx.isLt
        simp [hlt]
      rw [hmap]
      dsimp only [b1]
      rw [resFac.2.2.2.2, ← S.q_eq iCur]
    let prodIdx2 : Fin (k + 1) → Fin b2.gates.length := fun j =>
      if hj : j.val < k then
        ⟨(prodIdx0 ⟨j.val, hj⟩).val, lt_of_lt_of_le (prodIdx0 ⟨j.val, hj⟩).isLt ext02.le_len⟩
      else lastIdx
    ⟨b2, prodIdx2, hpc2, fun j => by
      by_cases hj : j.val < k
      · simp only [prodIdx2, dite_eq_left hj]
        dsimp only [b2, ext02, b0, prodIdx0]
        rw [(BuilderExt.trans resFac.2.1 ext12).preserves (prev.2.1 ⟨j.val, hj⟩), prev.2.2.2 ⟨j.val, hj⟩]
      · have hj_eq : j.val = k := by omega
        simp only [prodIdx2, dite_eq_right hj]
        rw [hev_last]
        congr 1
        ext
        exact hj_eq.symm⟩

private lemma CircuitBuilder.toCircuit_evalGate {F V : Type*} [CommRing F]
    (b : CircuitBuilder F V) (outs : List (Fin b.gates.length))
    (i : Fin b.gates.length) :
    (b.toCircuit outs).evalGate i = b.eval i := by
  obtain ⟨n, hn⟩ := i
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases hg : b.gates[n] with
    | var v =>
      rw [eval, ArithCircuit.evalGate_var (C := b.toCircuit outs) (v := v) (by simp [hg]),
        ArithCircuit.evalGate_var (C := b.toCircuit []) (v := v) (by simp [hg])]
    | const c =>
      rw [eval, ArithCircuit.evalGate_const (C := b.toCircuit outs) (c := c) (by simp [hg]),
        ArithCircuit.evalGate_const (C := b.toCircuit []) (c := c) (by simp [hg])]
    | sum terms =>
      rw [eval, ArithCircuit.evalGate_sum (C := b.toCircuit outs) (terms := terms) (by simp [hg]),
        ArithCircuit.evalGate_sum (C := b.toCircuit []) (terms := terms) (by simp [hg])]
      congr 1
      refine List.map_congr_left fun ⟨c, k⟩ hck => ?_
      have hklt : k < n := b.acyclic ⟨n, hn⟩ k
        (by change k ∈ b.gates[n].deps; rw [hg, Gate.deps]; exact List.mem_map.mpr ⟨(c, k), hck, rfl⟩)
      have hkN : k < b.gates.length := lt_trans hklt hn
      simp only [toCircuit, dite_eq_left hkN]
      congr 1
      change (b.toCircuit outs).evalGate ⟨k, hkN⟩ = b.eval ⟨k, hkN⟩
      exact ih k hklt hkN
    | prod inputs =>
      rw [eval, ArithCircuit.evalGate_prod (C := b.toCircuit outs) (inputs := inputs) (by simp [hg]),
        ArithCircuit.evalGate_prod (C := b.toCircuit []) (inputs := inputs) (by simp [hg])]
      congr 1
      refine List.map_congr_left fun k hk_mem => ?_
      have hklt : k < n := b.acyclic ⟨n, hn⟩ k
        (by change k ∈ b.gates[n].deps; rw [hg, Gate.deps]; exact hk_mem)
      have hkN : k < b.gates.length := lt_trans hklt hn
      simp only [toCircuit, dite_eq_left hkN]
      change (b.toCircuit outs).evalGate ⟨k, hkN⟩ = b.eval ⟨k, hkN⟩
      exact ih k hklt hkN

/-- Backward direction: any `CircuitSeq` of size `m` computing `target` compiles to an
    explicit `ArithCircuit` with `productCount = m` and `computes target`. -/
theorem CircuitSeq.toArithCircuit {F V : Type*} [CommRing F] {m : ℕ}
    (S : CircuitSeq F V m) (target : List (MvPolynomial V F))
    (hs : S.computes target) :
    ∃ C : ArithCircuit F V, C.productCount = m ∧ C.computes target := by
  let st := buildSeqStages S m le_rfl
  let b0 := st.1
  let prodIdx := st.2.1
  have hq : ∀ j : Fin m, b0.eval (prodIdx j) = S.q j := fun j => by
    simpa using st.2.2.2 j
  let resOut := compileList b0 prodIdx S.q hq target hs
  let b1 := resOut.1
  let C : ArithCircuit F V := b1.toCircuit resOut.2.2.1
  refine ⟨C, ?_, ?_⟩
  · change b1.productCount = m
    dsimp only [b1, b0]
    rw [resOut.2.2.2.1, st.2.2.1]
  · unfold ArithCircuit.computes ArithCircuit.evalOutputs
    dsimp only [C]
    change (resOut.2.2.1.map fun i => (b1.toCircuit resOut.2.2.1).evalGate i) = target
    have hmap : (resOut.2.2.1.map fun i => (b1.toCircuit resOut.2.2.1).evalGate i) =
        resOut.2.2.1.map b1.eval :=
      List.map_congr_left fun i _ => b1.toCircuit_evalGate resOut.2.2.1 i
    rw [hmap]
    dsimp only [b1]
    exact resOut.2.2.2.2

/-- Appending `F`-linear output combinations (`sum` gates) leaves `productCount` unchanged. -/
theorem ArithCircuit.appendLinearOutputs {F V : Type*} [CommRing F]
    (C : ArithCircuit F V) (target : List (MvPolynomial V F))
    (ht : ∀ f ∈ target, f ∈ Submodule.span F (affineSet F V ∪ Set.range C.toCircuitSeq.q)) :
    ∃ C' : ArithCircuit F V, C'.productCount = C.productCount ∧ C'.computes target :=
  C.toCircuitSeq.toArithCircuit target ht

end Equivalence

end CircuitModel

/-! ## Section 2: Finite-Dimensional Division Algebras (`FinDivAlg F d`) & Linear Obstructions -/

section DivisionAlgebra

/-- Finite-dimensional division algebra structure over an arbitrary field `F` (no unit assumed). -/
structure FinDivAlg (F : Type*) [Field F] (d : ℕ) where
  c : Fin d → Fin d → Fin d → F
  no_zero_divisors : ∀ x y : Fin d → F,
    (∀ s, ∑ a, ∑ b, c a b s * x a * y b = 0) → x = 0 ∨ y = 0

/-- Bilinear multiplication `D.mul x y` in `(Fin d → F)`. -/
def FinDivAlg.mul {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (x y : Fin d → F) : Fin d → F :=
  fun s => ∑ a, ∑ b, D.c a b s * x a * y b

/-- Opposite division algebra `D.op` swapping `x ↔ y`. -/
def FinDivAlg.op {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d) : FinDivAlg F d where
  c := fun b a s => D.c a b s
  no_zero_divisors := by
    intro x y h
    have h' : ∀ s, ∑ a, ∑ b, D.c a b s * y a * x b = 0 := by
      intro s
      rw [Finset.sum_comm]
      simpa [mul_assoc, mul_left_comm, mul_comm] using h s
    exact (D.no_zero_divisors y x h').symm

/-- Polynomial tuple representing bilinear multiplication in `D`. -/
noncomputable def divAlgPolys {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d) :
    List (MvPolynomial (Fin d ⊕ Fin d) F) :=
  List.ofFn fun s : Fin d =>
    ∑ a : Fin d, ∑ b : Fin d,
      MvPolynomial.C (D.c a b s) * MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)

/-- Direct sum of `D` with an independent polynomial list `ψ` over `X₂`. -/
noncomputable def divAlgDirectSum {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    {X₂ : Type*} (ψ : List (MvPolynomial X₂ F)) :
    List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F) :=
  (divAlgPolys D).map (MvPolynomial.rename Sum.inl) ++
    ψ.map (MvPolynomial.rename Sum.inr)

/-- Field-universal zero-locus subspace dichotomy (valid over EVERY field, including `𝔽_2`). -/
theorem zero_locus_subspace_dichotomy {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (W : Submodule F ((Fin d → F) × (Fin d → F)))
    (hW : ∀ p ∈ W, D.mul p.1 p.2 = 0) :
    (∀ p ∈ W, p.1 = 0) ∨ (∀ p ∈ W, p.2 = 0) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨p, hpW, hp1⟩, ⟨q, hqW, hq2⟩⟩ := hnot
  have hp0 : D.mul p.1 p.2 = 0 := hW p hpW
  have hp2 : p.2 = 0 :=
    (D.no_zero_divisors p.1 p.2 (fun s => congrFun hp0 s)).resolve_left hp1
  have hq0 : D.mul q.1 q.2 = 0 := hW q hqW
  have hq1 : q.1 = 0 :=
    (D.no_zero_divisors q.1 q.2 (fun s => congrFun hq0 s)).resolve_right hq2
  have hpqW : p + q ∈ W := W.add_mem hpW hqW
  have hpq0 : D.mul (p + q).1 (p + q).2 = 0 := hW (p + q) hpqW
  have heq1 : (p + q).1 = p.1 := by simp [hq1]
  have heq2 : (p + q).2 = q.2 := by simp [hp2]
  rw [heq1, heq2] at hpq0
  rcases D.no_zero_divisors p.1 q.2 (fun s => congrFun hpq0 s) with h | h
  · exact hp1 h
  · exact hq2 h

/-- No nontrivial `F`-linear combination of `D`'s outputs has bilinear rank `≤ 1` when `2 ≤ d`. -/
theorem divAlg_no_rank1_combination {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d)
    (D : FinDivAlg F d) (lam ℓ m : Fin d → F) (hlam : lam ≠ 0) :
    ¬ (∀ x y : Fin d → F,
        ∑ s, lam s * D.mul x y s = (∑ a, ℓ a * x a) * (∑ b, m b * y b)) := by
  intro hEq
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hx0 : ∃ x0 : Fin d → F, x0 ≠ 0 ∧ ∑ a, ℓ a * x0 a = 0 := by
    by_cases h0 : ℓ i0 = 0
    · refine ⟨Pi.single i0 1, ?_, ?_⟩
      · intro h
        have := congrFun h i0
        simp at this
      · rw [Finset.sum_eq_single i0]
        · simp [h0]
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro ha; exact absurd (Finset.mem_univ i0) ha
    · refine ⟨ℓ i1 • Pi.single i0 1 - ℓ i0 • Pi.single i1 1, ?_, ?_⟩
      · intro h
        have := congrFun h i1
        simp [Pi.single_eq_of_ne (Ne.symm hi01)] at this
        exact h0 this
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i0 (fun a _ ha => by simp [Pi.single_eq_of_ne ha])
            (fun ha => absurd (Finset.mem_univ i0) ha),
          Finset.sum_eq_single i1 (fun a _ ha => by simp [Pi.single_eq_of_ne ha])
            (fun ha => absurd (Finset.mem_univ i1) ha)]
        simp [mul_comm]
  obtain ⟨x0, hx0_ne, hx0_ker⟩ := hx0
  have hzero : ∀ y : Fin d → F, ∑ s, lam s * D.mul x0 y s = 0 := by
    intro y
    rw [hEq x0 y, hx0_ker, zero_mul]
  let Mx : (Fin d → F) →ₗ[F] (Fin d → F) :=
    { toFun := D.mul x0
      map_add' := fun y₁ y₂ => by
        ext s
        simp only [FinDivAlg.mul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext s
        simp only [FinDivAlg.mul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring }
  have hinj : Function.Injective Mx := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hmul0 : ∀ s, ∑ a, ∑ b, D.c a b s * x0 a * y b = 0 := fun s => congrFun hy s
    exact (D.no_zero_divisors x0 y hmul0).resolve_left hx0_ne
  have hsurj : Function.Surjective Mx := LinearMap.injective_iff_surjective.mp hinj
  have hex_s0 : ∃ s0 : Fin d, lam s0 ≠ 0 := Function.ne_iff.mp hlam
  obtain ⟨s0, hs0⟩ := hex_s0
  obtain ⟨y0, hy0⟩ := hsurj (Pi.single s0 1)
  have hval := hzero y0
  change D.mul x0 y0 = Pi.single s0 (1 : F) at hy0
  have hMy : ∀ s, D.mul x0 y0 s = (Pi.single s0 (1 : F) : Fin d → F) s := fun s => by
    exact congrFun hy0 s
  simp_rw [hMy] at hval
  rw [Finset.sum_eq_single s0] at hval
  · simp at hval
    exact hs0 hval
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · intro hs
    exact absurd (Finset.mem_univ s0) hs

end DivisionAlgebra

end UnboundedFanInM2
