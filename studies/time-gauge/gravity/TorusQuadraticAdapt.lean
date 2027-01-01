import TorusQuadraticSupport
import TorusQuadraticBridge

/-! # Transporting bounded measurements on selected waves. -/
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
variable {a s c : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

theorem Supported.mul {S : Finset Site} {P Q : End}
    (hp : Supported S P) (hq : Supported S Q) : Supported S (P*Q) := by
  obtain ⟨F,hF,h⟩ := hp
  obtain ⟨G,hG,g⟩ := hq
  exact ⟨F*G,fun x => by rw [ContinuousLinearMap.mul_apply,hF,hG]; rfl,
    fun i hi n m => (h i hi n m).mul_left (g i hi n m)⟩

theorem forget {P : End} (hp : Supported A P) (t : ℝ) (x : ↥neutral) :
    pull (evolution β ρ w) P t t x = pull (localU β ρ w A) P t t x := by
  apply (evolution β ρ w t).injective
  unfold pull
  rw [LinearIsometryEquiv.apply_symm_apply,split_evolution β ρ w A,
    split_evolution β ρ w A,LinearIsometryEquiv.apply_symm_apply,pass β ρ w A hp]

/-- Transport a bounded operation by the independently specified finite active
Hamiltonian. It requires no action on the spectators or the nonlinear propagator. -/
def adapt (t : ℝ) (P : End) : End :=
  let D := (active_regular β ρ w A 0).path
  D.U β.hbar⁻¹ 0 t * P * D.U β.hbar⁻¹ t 0

theorem adapt_apply (t : ℝ) (P : End) (x : ↥neutral) :
    adapt β ρ w A t P x = localU β ρ w A t (P ((localU β ρ w A t).symm x)) := rfl

theorem adapt_supported {P : End} (hp : Supported A P) (t : ℝ) :
    Supported A (adapt β ρ w A t P) :=
  ((active_supported β ρ w A 0 t).mul hp).mul (active_supported β ρ w A t 0)

theorem adapt_bound {P : End} (hb : ‖P‖ ≤ 1) (t : ℝ) : ‖adapt β ρ w A t P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [adapt_apply,LinearIsometryEquiv.norm_map]
  exact (P.le_of_opNorm_le hb _).trans (by rw [LinearIsometryEquiv.norm_map])

theorem exact_adapt {P : End} (hp : Supported A P) (t : ℝ) (x : ↥neutral) :
    pull (evolution β ρ w) (adapt β ρ w A t P) t t x = P x := by
  rw [forget β ρ w A (adapt_supported β ρ w A hp t)]
  unfold pull
  rw [adapt_apply,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]

theorem adapt_form (t : ℝ) (P : End) (x y : ↥neutral) :
    ⟪localU β ρ w A t x, adapt β ρ w A t P (localU β ρ w A t y)⟫_ℂ = ⟪x,P y⟫_ℂ := by
  rw [adapt_apply,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map]
#print axioms Supported.mul
#print axioms forget
#print axioms adapt_apply
#print axioms adapt_supported
#print axioms adapt_bound
#print axioms exact_adapt
#print axioms adapt_form

end ADM.Quantum.Osgood.Quadratic
