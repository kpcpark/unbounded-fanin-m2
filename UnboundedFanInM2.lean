import UnboundedFanInM2.Model
import UnboundedFanInM2.Elimination
import UnboundedFanInM2.M2Orbits
import UnboundedFanInM2.M2HessianAndOrbit1
import UnboundedFanInM2.M2QuadraticRank
import UnboundedFanInM2.PartialHomogE13
import UnboundedFanInM2.M2Orbit3aAndMain

namespace UnboundedFanInM2

/-- Unified entry-point theorem: `C_∞(M_2) = 7` over EVERY field (with the characteristic-2,
    characteristic-≠2 and characteristic-0 specializations), Strassen's 7-product upper bound,
    `Orbit 1` (`≥ 6`), and `6 ≤ C_∞` on Orbits `2, 3a, 3b, 4, 5`, all over every `[Field F]`. -/
theorem main_theorems_summary.{u} :
    (∀ (F : Type u) [Field F],
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7)) ∧
    (∀ (F : Type u) [Field F], (2 : F) = 0 →
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7)) ∧
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7)) ∧
    (∀ (F : Type u) [Field F] [CharZero F],
      (∀ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) → 7 ≤ C.productCount) ∧
      (∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7)) ∧
    (∀ (F : Type u) [Field F],
      ∃ C : ArithCircuit F (Fin 8), C.computes (m2Polys F) ∧ C.productCount = 7) ∧
    (∀ (F : Type u) [Field F] (C : ArithCircuit F (Fin 7)),
      C.computes (orbitPolys F .orbit1) → 6 ≤ C.productCount) ∧
    (∀ (F : Type u) [Field F],
      ∀ orb ∈ ([M2Orbit.orbit2, .orbit3b, .orbit4, .orbit5] : List M2Orbit),
        ∀ C : ArithCircuit F (Fin 7), C.computes (orbitPolys F orb) → 6 ≤ C.productCount) ∧
    (∀ (F : Type u) [Field F],
      ∀ (C : ArithCircuit F (Fin 7)), C.computes (orbitPolys F .orbit3a) → 6 ≤ C.productCount) :=
  ⟨m2_unbounded_fanin_exact.{u},
   m2_unbounded_fanin_exact_char_two.{u},
   m2_unbounded_fanin_exact_char_ne_two.{u},
   m2_unbounded_fanin_exact_char_zero.{u},
   m2_strassen_upper_bound.{u},
   orbit1_unbounded_fanin_lb.{u},
   orbit_e13_c_infty_ge_six.{u},
   orbit3a_unbounded_fanin_lb.{u}⟩

end UnboundedFanInM2
