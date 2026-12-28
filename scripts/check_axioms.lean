import Lean
import UnboundedFanInM2

/-!
Fail-closed axiom audit script for `UnboundedFanInM2` (Lean 4.36.0 + Mathlib4 v4.36.0).

Inspects all 24 exported declarations across the implementation modules and root barrel
via dependency-free `Lean.collectAxioms` against the strict allowlist
`{propext, Classical.choice, Quot.sound}` and checks `!info.isUnsafe`, throwing a fatal
non-zero elaboration error if any declaration is missing, duplicated, unsafe, or depends
on any disallowed axiom (including `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
or custom axioms).
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited : List Name := [
    -- M2Orbits (2)
    ``UnboundedFanInM2.lemma_e18_hyperplane_reduction,
    ``UnboundedFanInM2.m2_hyperplane_six_orbits,
    -- M2HessianAndOrbit1 (5)
    ``UnboundedFanInM2.orbit3b_g0_eq_zero_of_rank2,
    ``UnboundedFanInM2.orbit_no_rank2,
    ``UnboundedFanInM2.orbit3a_unique_rank2_line,
    ``UnboundedFanInM2.orbit_has_hessian_rank4,
    ``UnboundedFanInM2.orbit1_unbounded_fanin_lb,
    -- M2QuadraticRank (4)
    ``UnboundedFanInM2.strassen_commutator_rank_lb,
    ``UnboundedFanInM2.orbit2_bilinear_rank_ge_six,
    ``UnboundedFanInM2.pure_B_ufd_confinement,
    ``UnboundedFanInM2.orbit_c2_ge_six,
    -- PartialHomogE13 (3)
    ``UnboundedFanInM2.direct_psi_factor_uniqueness,
    ``UnboundedFanInM2.lemma_e13_arbitrary_depth,
    ``UnboundedFanInM2.orbit_e13_c_infty_ge_six,
    -- M2Orbit3aAndMain (9)
    ``UnboundedFanInM2.orbit3a_unbounded_fanin_lb,
    ``UnboundedFanInM2.m2_strassen_upper_bound,
    ``UnboundedFanInM2.m2_unbounded_fanin_lb,
    ``UnboundedFanInM2.m2_unbounded_fanin_exact,
    ``UnboundedFanInM2.m2_unbounded_fanin_exact_char_two,
    ``UnboundedFanInM2.m2_unbounded_fanin_exact_F2,
    ``UnboundedFanInM2.m2_unbounded_fanin_lb_char_ne_two,
    ``UnboundedFanInM2.m2_unbounded_fanin_exact_char_ne_two,
    ``UnboundedFanInM2.m2_unbounded_fanin_exact_char_zero,
    -- Root barrel UnboundedFanInM2 (1)
    ``UnboundedFanInM2.main_theorems_summary
  ]
  if audited.length != 24 || audited.eraseDups.length != 24 then
    throwError m!"FAIL-CLOSED AXIOM AUDIT: expected 24 unique declarations, found {audited.length} ({audited.eraseDups.length} unique)"
  let env ← getEnv
  let mut violations : Array String := #[]
  for declName in audited do
    match env.find? declName with
    | none =>
      violations := violations.push s!"missing declaration: {declName}"
    | some info =>
      if info.isUnsafe then
        violations := violations.push s!"unsafe declaration: {declName}"
      else
        let axioms ← liftCoreM (Lean.collectAxioms declName)
        let disallowed := axioms.filter fun ax => !allowed.contains ax
        if !disallowed.isEmpty then
          violations := violations.push s!"{declName} uses disallowed axiom(s): {disallowed.toList}"
        else
          IO.println s!"  [OK] {declName} : {axioms.toList}"
  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AXIOM AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: {audited.length} exported declarations depend strictly on {allowed}."
