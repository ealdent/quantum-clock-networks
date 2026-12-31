import ModularTime.AreaOrders
import ModularTime.GowMoments

/-! Direct propagation estimates for local frequency prescriptions.
All derivatives are deduced from the three physical equations.
No exactly transported reference is required. -/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

variable {h z u : ℝ} {d : ℕ} {f : Fn}
def defect (f : Fn) (u : ℝ) := rad f u - (f u)^2
def moment (m : Moments h) (z : ℝ) : Cov := ⟨m.P z,m.Q z,m.R z⟩
def localRef (f : Fn) (u : ℝ) := Cov.ref (f u) (shear f u)
def energy (f : Fn) (m : Moments h) (z : ℝ) :=
  (localRef f (h/z)).loss (moment m z)
def track (f : Fn) (d : ℕ) (m : Moments h) (z : ℝ) :=
  energy f m z + h^(2*d)

theorem physical (m : Moments h) (hz : 0 < z) : (moment m z).phys := by
  refine ⟨m.pos _ hz,?_⟩
  change 1 ≤ m.P z*m.Q z - (m.R z)^2
  linarith only [m.heis z hz]

theorem energy_eq (m : Moments h) (hf : 0 < f (h/z)) :
    energy f m z = f (h/z)*m.P z +
      (m.Q z-2*shear f (h/z)*m.R z+(shear f (h/z))^2*m.P z)/f (h/z) - 2 :=
  Cov.ref_loss hf _ _

theorem energy_pos (m : Moments h) (hz : 0 < z) (hf : 0 < f (h/z)) :
    0 ≤ energy f m z :=
  Cov.nonneg (Cov.ref_ground hf _) (physical m hz)

theorem track_nonneg (m : Moments h) (d : ℕ) (hz : 0 < z) (hf : 0 < f (h/z)) :
    0 ≤ track f d m z :=
  add_nonneg (energy_pos m hz hf) (pow_pos m.hp _).le

theorem freq_deriv (hh : 0 < h) (hz : 0 < z)
    (hf : 0 < f (h/z)) (hd : DifferentiableAt ℝ f (h/z)) :
    HasDerivAt (fun t => f (h/t)) (-2*shear f (h/z)*f (h/z)/h) z := by
  have hu : HasDerivAt (fun t : ℝ => h/t) (-h/z^2) z := by
    simpa using (hasDerivAt_const z h).div (hasDerivAt_id' z) hz.ne'
  convert hd.hasDerivAt.comp z hu using 1
  dsimp only
  unfold shear J Euler
  field_simp

theorem shear_deriv (hh : 0 < h) (hz : 0 < z)
    (hd : DifferentiableAt ℝ (J f) (h/z)) :
    HasDerivAt (fun t => shear f (h/t))
      ((defect f (h/z)+(f (h/z))^2-q h z-(shear f (h/z))^2)/h) z := by
  have hu : HasDerivAt (fun t : ℝ => h/t) (-h/z^2) z := by
    simpa using (hasDerivAt_const z h).div (hasDerivAt_id' z) hz.ne'
  convert ((hu.mul (hd.hasDerivAt.comp z hu)).div_const 2) using 1
  dsimp only [Function.comp_apply]
  unfold defect rad K shear Euler q
  field_simp
  ring

def drift (f : Fn) (m : Moments h) (z : ℝ) :=
  2*defect f (h/z)*(shear f (h/z)*m.P z-m.R z)/(h*f (h/z))

theorem track_deriv (m : Moments h) (d : ℕ) (hz : 0 < z)
    (hf : 0 < f (h/z)) (hd : DifferentiableAt ℝ f (h/z))
    (hj : DifferentiableAt ℝ (J f) (h/z)) :
    HasDerivAt (track f d m) (drift f m z) z := by
  have hp := m.hp
  have a := freq_deriv hp hz hf hd
  have b := shear_deriv hp hz hj
  have p := m.dp _ hz
  have q' := m.dq _ hz
  have r := m.dr _ hz
  have aux := ((((a.mul p).add
    (((q'.sub ((b.const_mul 2).mul r)).add ((b.pow 2).mul p)).div a hf.ne')).sub_const 2).add_const (h^(2*d)))
  have he : (fun t => f (h/t)*m.P t +
      (m.Q t-2*shear f (h/t)*m.R t+(shear f (h/t))^2*m.P t)/f (h/t) - 2 + h^(2*d))
      =ᶠ[𝓝 z] track f d m := by
    filter_upwards [a.continuousAt.eventually (lt_mem_nhds hf)] with t ht
    unfold track
    exact congrArg (· + h^(2*d)) (energy_eq m ht).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ he.symm
  convert aux using 1
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Nat.cast_ofNat]
  unfold drift
  field_simp
  ring

end ModularTime.Gowdy.WKB
