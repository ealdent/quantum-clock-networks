import TorusQuadraticSequence
import TorusQuadraticSingular

/-! # Disjoint representations and an obstruction in the norm closure. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}


open Sequence (origin)
open Pair.Sample (signal)
open Singular (probe probe_local)
variable (w : Window u a) (p q : Reading a)

/-- At distinct readings the two representations on the original physical
Hilbert space have no common nonzero bounded intertwiner. -/
theorem closed_disjoint (hne : p ≠ q) {R : End}
    (h : ∀ P : completed, R * (closedDynamics w (origin w) p P).val =
      (closedDynamics w (origin w) q P).val * R) : R = 0 := by
  refine Singular.disjoint w w p.property q.property (mt Subtype.ext hne) ?_
  intro A P hp hk
  let Q : instruments := ⟨P,mem_instruments.mpr ⟨A,hp,hk⟩⟩
  have r := h (includeOp Q)
  rw [closedDynamics_include,closedDynamics_include,includeOp_val,includeOp_val,
    dynamics_apply w _ _ Q hp,dynamics_apply w _ _ Q hp] at r
  exact r

theorem closed_price {R : End} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ P : completed, ‖P‖ ≤ 1 →
      ‖R * (closedDynamics w (origin w) p P).val -
        (closedDynamics w (origin w) q P).val * R‖ ≤ ε) :
    |signal p.val - signal q.val| * ‖R‖ ≤ ε := by
  refine Singular.intertwiner_price w w p.property q.property he ?_
  refine Eventually.of_forall fun n => ?_
  let Q : instruments := ⟨probe n,mem_instruments.mpr ⟨_,probe_local n⟩⟩
  have r := h (includeOp Q) (Singular.probe_bound n)
  rw [closedDynamics_include,closedDynamics_include,includeOp_val,includeOp_val,
    dynamics_apply w _ _ Q (probe_local n).1,dynamics_apply w _ _ Q (probe_local n).1] at r
  exact r

/-- Obstruction to internal implementation for every choice of the two
endpoints, with an arbitrary (even nonunitary) candidate in the closure. -/
theorem outer_price {R : completed} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ P : completed, ‖P‖ ≤ 1 → ‖R*P - closedDynamics w p q P*R‖ ≤ ε) :
    |signal p.val - signal q.val| * ‖R‖ ≤ ε := by
  rw [←closedDynamics_norm w (origin w) p R]
  refine closed_price w p q (R := (closedDynamics w (origin w) p R).val) he ?_
  intro P hp
  have hr := h P hp
  rw [←closedDynamics_norm w (origin w) p, map_sub, map_mul, map_mul, closedDynamics_comp] at hr
  exact hr

theorem outer (hneq : p ≠ q) {R : completed}
    (h : ∀ P : completed, R*P = closedDynamics w p q P*R) : R = 0 := by
  have hl : (closedDynamics w (origin w) p R).val = 0 := by
    apply closed_disjoint w p q hneq
    intro P
    have hr := congrArg (closedDynamics w (origin w) p) (h P)
    rw [map_mul,map_mul,closedDynamics_comp] at hr
    exact congrArg Subtype.val hr
  apply (closedDynamics w (origin w) p).injective
  rw [map_zero]
  exact Subtype.ext hl

#print axioms closed_disjoint
#print axioms closed_price
#print axioms outer_price
#print axioms outer

end ADM.Quantum.Osgood.Quadratic
