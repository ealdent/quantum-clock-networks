import TorusCanonicalShearGateSpin

/-! # A circuit for each pulse, using a balanced splitter and opposite controls -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.GroupLaw (kick_zero kick_add phase_deriv kick_bound)
open ADM.Slice.Pair (Op)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {S T : Op E} {H M t : ℝ}
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Gate Ports coin coin_norm hadamard parallel)
variable {z : ℂ}


def splitter (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hz : ‖z‖ = 1) : Gate (Ports E) :=
  hadamard.trans (parallel (LinearIsometryEquiv.refl ℂ E) (ADM.Slice.Pointer.phase z hz))

omit [CompleteSpace E] in
theorem splitting (hz : ‖z‖ = 1) (x y : E) :
    splitter E hz (join x y) = rail E hz x + rail E (show ‖-z‖ = 1 by rw [norm_neg,hz]) y := by
  change join (coin • (x+y)) (z • coin • (x-y)) =
    join (coin • x + coin • y) (z • coin • x + (-z) • coin • y)
  rw [smul_add,smul_sub,smul_sub,neg_smul,sub_eq_add_neg]

omit [CompleteSpace E] in
theorem kick_scale (t l : ℝ) (S : Op E) :
    kick t (l • S) = kick (t*l) S := by
  rw [kick,kick,← Complex.coe_smul,smul_smul,Complex.ofReal_mul,mul_assoc]

theorem kick_flip (h : IsSelfAdjoint S) (hz : ‖z‖ = 1) (t : ℝ) (x y : E) :
    kick t (flip z S) (splitter E hz (join x y)) =
      splitter E hz (join (kick t S x) (kick (-t) S y)) := by
  have hn : ‖-z‖ = 1 := by rw [norm_neg,hz]
  have hn' : kick t (-S) = kick (-t) S := by
    simpa only [neg_one_smul,mul_neg,mul_one] using kick_scale t (-1) S
  rw [splitting,splitting,map_add,
    exact_kick (flip_sa _ _) (rail E hz) (conjugated h hz),
    exact_kick (flip_sa _ _) (rail E hn) (conjugated_neg h hn),hn']

/-- Fixed preprocessing and postprocessing around two opposite pulses.
This expression requires no block Hamiltonian as primitive. -/
def dual (hz : ‖z‖ = 1) (f g : E → E) (v : Ports E) : Ports E :=
  let w := (splitter E hz).symm v
  splitter E hz (join (f w.ofLp.1) (g w.ofLp.2))

theorem dual_eq (h : IsSelfAdjoint S) (hz : ‖z‖ = 1) (t : ℝ) (v : Ports E) :
    dual hz (kick t S) (kick (-t) S) v = kick t (flip z S) v := by
  suffices ∀ u : Ports E, dual hz (kick t S) (kick (-t) S) (splitter E hz u) =
      kick t (flip z S) (splitter E hz u) by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using this ((splitter E hz).symm v)
  intro u
  unfold dual
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (kick_flip h hz t u.ofLp.1 u.ofLp.2).symm

#print axioms dual_eq
#print axioms kick_scale
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Synthesis
