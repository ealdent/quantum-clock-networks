import GowdyCrossVolumeMatch

/-! # The geometric clock satisfies its Hamilton equation on the actual vacuum solution -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Canonical
open ArealForm (u)
variable {ε L t : ℝ} {φ ψ γ : Field}

/-- Keep the instantaneous wave data and the orbit area fixed. -/
def reducedEnergy (P C k : ℝ) := P - 3*k/4 + k⁻¹*C

def totalP (ε L : ℝ) (φ : Field) (t : ℝ) :=
  ∫ x in 0..2*π, shiftedP ε L φ (t,x)

theorem energy_on_slice (hε : ε^2 = 1) (hL : 0 < L) (ht : 0 < t)
    (hφ : Smooth2 φ) (hγ : Smooth2 γ) (he : Equations φ ψ γ) :
    logHamiltonian ε L φ ψ t =
      reducedEnergy (totalP ε L φ t) (positiveTerm ε L φ ψ t) (4*π*ε*L) :=
  logHamiltonian_eq hε hL ht hφ.regular hγ.regular he

theorem energy_derivative (P C : ℝ) {k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (reducedEnergy P C) (-(3/4+C/k^2)) k := by
  have h := ((hasDerivAt_const k P).sub (((hasDerivAt_id' k).const_mul 3).div_const 4)).add
    (((hasDerivAt_id' k).inv hk).mul_const C)
  refine h.congr_deriv ?_
  ring

def atLogArea (L : ℝ) (φ ψ γ : Field) (b : ℝ) := geometric L (exp b) φ ψ γ

theorem atLogArea_eq (hL : 0 < L) (φ ψ γ : Field) :
    atLogArea L φ ψ γ = fun b => Convex.logVolume L φ ψ γ (b-log L) := by
  funext b
  unfold atLogArea geometric Convex.logVolume
  rw [exp_sub,exp_log hL]

theorem atLogArea_rate (hL : 0 < L) (hφ : Smooth2 φ) (hγ : Smooth2 γ)
    (he : Equations φ ψ γ) (b : ℝ) :
    HasDerivAt (atLogArea L φ ψ γ)
      (deriv (Convex.logVolume L φ ψ γ) (b-log L)) b := by
  rw [atLogArea_eq hL]
  have h := ((Convex.logVolume_rate hL hφ hγ he (b-log L)).differentiableAt.hasDerivAt).comp
    b ((hasDerivAt_id' b).sub_const (log L))
  rw [mul_one] at h
  exact h

theorem volume_clock (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) : Volume.Clock (atLogArea L φ ψ γ) := by
  intro b
  rw [(atLogArea_rate hL hφ hγ he b).deriv]
  exact Convex.clock hL hφ hψ hγ he _

/-- The sign is fixed by the ADM one-form −k dG. -/
theorem hamilton_speed (hε : ε^2 = 1) (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (b : ℝ) :
    deriv (atLogArea L φ ψ γ) b =
      -deriv (reducedEnergy (totalP ε L φ (exp b/L))
        (positiveTerm ε L φ ψ (exp b/L))) (4*π*ε*L) := by
  rw [(atLogArea_rate hL hφ hγ he b).deriv,slope_from_ADM hε hL hφ hψ hγ he,
    exp_sub,exp_log hL,(energy_derivative _ _ (momentum_ne hε hL)).deriv,neg_neg]

#print axioms energy_on_slice
#print axioms energy_derivative
#print axioms atLogArea_eq
#print axioms atLogArea_rate
#print axioms volume_clock
#print axioms hamilton_speed

end ADM.Gowdy.Cross.VolumeForm
