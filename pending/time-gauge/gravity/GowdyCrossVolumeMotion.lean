import GowdyCrossVolumeForces

/-! # Evolve the four canonical fields using the geometric clock -/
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

/-- Read area and areal time from geometric log volume. -/
def logAreaAt (L : ℝ) (φ ψ γ : Field) := Function.invFun (atLogArea L φ ψ γ)

def sliceTime (L : ℝ) (φ ψ γ : Field) (g : ℝ) := exp (logAreaAt L φ ψ γ g)/L

theorem area_rate (hε : ε^2 = 1) (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (g : ℝ) :
    HasDerivAt (logAreaAt L φ ψ γ)
      (speed (positiveTerm ε L φ ψ (sliceTime L φ ψ γ g)) (4*π*ε*L))⁻¹ g := by
  refine ((volume_clock hL hφ hψ hγ he).inverse_rate g).congr_deriv ?_
  rw [hamilton_speed hε hL hφ hψ hγ he,(energy_derivative _ _ (momentum_ne hε hL)).deriv,neg_neg]
  rfl

theorem sliceTime_rate (hε : ε^2 = 1) (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (g : ℝ) :
    HasDerivAt (sliceTime L φ ψ γ)
      (sliceTime L φ ψ γ g / speed (positiveTerm ε L φ ψ (sliceTime L φ ψ γ g)) (4*π*ε*L)) g := by
  refine ((area_rate hε hL hφ hψ hγ he g).exp.div_const L).congr_deriv ?_
  unfold sliceTime
  ring

def follows (ε L : ℝ) (φ ψ γ : Field) (g x : ℝ) : Prop :=
  let T := sliceTime L φ ψ γ
  let z := (T g,x)
  let k := 4*π*ε*L
  let R := L*T g
  let q := shiftedQ L φ z
  let m := M ε L φ ψ z
  let d := speed (positiveTerm ε L φ ψ (T g)) k
  HasDerivAt (fun s => shiftedQ L φ (T s,x)) (qVelocity k (shiftedP ε L φ z)/d) g ∧
  HasDerivAt (fun s => ψ (T s,x)) (shapeVelocity k R q m/d) g ∧
  HasDerivAt (fun s => shiftedP ε L φ (T s,x))
    (qForce k R q (dx (dx φ) z) m (dx ψ z)/d) g ∧
  HasDerivAt (fun s => M ε L φ ψ (T s,x))
    (shapeForce k q (dx φ z) (dx ψ z) (dx (dx ψ) z)/d) g

theorem motion_by_volume (hε : ε^2 = 1) (hL : 0 < L) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hγ : Smooth2 γ) (he : Equations φ ψ γ) (g x : ℝ) : follows ε L φ ψ γ g x := by
  have ht : 0 < sliceTime L φ ψ γ g := div_pos (exp_pos _) hL
  have hs := sliceTime_rate hε hL hφ hψ hγ he g
  obtain ⟨hq,hy⟩ := kinematic hε hL ht φ ψ x
  obtain ⟨hp,hm⟩ := forces hε hL ht he x
  unfold follows
  dsimp only
  rw [hq,hy,hp,hm]
  refine ⟨?_,?_,?_,?_⟩
  · refine (((hφ.regular.t (sliceTime L φ ψ γ g,x) ht).add_const (log L)).comp g hs).congr_deriv ?_
    ring
  · refine ((hψ.regular.t (sliceTime L φ ψ γ g,x) ht).comp g hs).congr_deriv ?_
    ring
  · refine ((p_rate hφ.regular ht ε L x).comp g hs).congr_deriv ?_
    ring
  · refine ((m_rate hφ.regular hψ.regular ht ε L x).comp g hs).congr_deriv ?_
    ring

#print axioms area_rate
#print axioms sliceTime_rate
#print axioms follows
#print axioms motion_by_volume

end ADM.Gowdy.Cross.VolumeForm
