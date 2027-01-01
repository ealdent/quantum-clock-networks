import GowdyArealActionClock

/-!
# The ADM form with physical area as parameter

On the positive half-line the substitution T = r/L makes the actual
Killing area equal to the independent variable. The coefficient of dr
is minus the signed Hamiltonian density.
-/
noncomputable section
namespace ADM.Gowdy.ArealAction
open ArealForm (u)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

variable {L r x df dg ε : ℝ} {f g : ℝ → Field} {φ γ : Field}

theorem area_param (hL : 0 < L) (hr : 0 < r) (f g : ℝ → Field) (x : ℝ) :
    clock (fun _ => L) (fun b => b / L) f g x r = r := by
  rw [clock_eq (T := fun b => b / L) (l := fun _ => L) (div_pos hr hL) hL]
  exact mul_div_cancel₀ _ hL.ne'

theorem area_param_deriv (hL : 0 < L) (hr : 0 < r) (f g : ℝ → Field) (x : ℝ) :
    HasDerivAt (clock (fun _ => L) (fun b => b / L) f g x) 1 r := by
  have h := clock_deriv (T := fun b => b / L) (a := r) (div_pos hr hL) hL
    (hasDerivAt_const r L) ((hasDerivAt_id' r).div_const L) f g x
  simpa only [zero_mul,zero_add,mul_div_cancel₀ _ hL.ne'] using h

/-- Arbitrary field paths parametrized by the area of the scaled metric. -/
theorem area_action (ε : ℝ) (hL : 0 < L) (hr : 0 < r)
    (hφ : Regular (f r)) (hγ : Regular (g r)) (h : Potential (f r) (g r))
    (hf : HasDerivAt (fun b => f b (b/L,x)) df r)
    (hg : HasDerivAt (fun b => g b (b/L,x)) dg r) :
    pull ε (fun _ => L) (fun b => b/L) f g r x +
      ε * deriv (fun b => L * g b (b/L,x)) r =
      ε * L * u (f r) (r/L,x) * df - ε * density (f r) (r/L,x) := by
  simpa only [mul_zero,add_zero,mul_one] using
    physical_potential (T := fun b => b/L) ε (div_pos hr hL) hL hφ hγ h
      (hasDerivAt_const r L) ((hasDerivAt_id' r).div_const L) hf hg
      (area_param_deriv hL hr f g x)

/-- A single spacetime field read at the physical area r. -/
theorem field_deriv (hL : 0 < L) (hr : 0 < r) (hφ : Regular φ) (x : ℝ) :
    HasDerivAt (fun b => φ (b/L,x)) (dt φ (r/L,x) / L) r := by
  have h := (hφ.t (r/L,x) (div_pos hr hL)).comp r ((hasDerivAt_id' r).div_const L)
  simpa only [Function.comp_def,mul_one_div] using h

theorem trajectory (ε : ℝ) (hL : 0 < L) (hr : 0 < r)
    (hφ : Regular φ) (hγ : Regular γ) (h : Potential φ γ) (x : ℝ) :
    pull ε (fun _ => L) (fun b => b/L) (fun _ => φ) (fun _ => γ) r x +
      ε * deriv (fun b => L * γ (b/L,x)) r =
      ε * L * u φ (r/L,x) * deriv (fun b => φ (b/L,x)) r - ε * dt γ (r/L,x) := by
  rw [(field_deriv hL hr hφ x).deriv,potential_rate (p := (r/L,x)) h (div_pos hr hL)]
  exact area_action (f := fun _ => φ) (g := fun _ => γ) ε hL hr hφ hγ h
    (field_deriv hL hr hφ x) (field_deriv hL hr hγ x)

/-- Momentum conjugate to the polarization at fixed overall scale. -/
def canonical (ε L : ℝ) (φ : Field) (r x : ℝ) := ε * L * u φ (r/L,x)

/-- The slope argument v is the spatial derivative of the polarization. -/
def hamiltonian (ε L r m v : ℝ) := ε * (m^2 / r + r * v^2) / (2 * L)

theorem hamiltonian_eq (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r) (φ : Field) (x : ℝ) :
    hamiltonian ε L r (canonical ε L φ r x) (dx φ (r/L,x)) = ε * density φ (r/L,x) := by
  simp only [hamiltonian,canonical,density,mul_pow,hε,one_mul]
  field_simp

theorem canonical_action (hε : ε^2 = 1) (hL : 0 < L) (hr : 0 < r)
    (hφ : Regular (f r)) (hγ : Regular (g r)) (h : Potential (f r) (g r))
    (hf : HasDerivAt (fun b => f b (b/L,x)) df r)
    (hg : HasDerivAt (fun b => g b (b/L,x)) dg r) :
    pull ε (fun _ => L) (fun b => b/L) f g r x +
      ε * deriv (fun b => L * g b (b/L,x)) r =
      canonical ε L (f r) r x * df -
      hamiltonian ε L r (canonical ε L (f r) r x) (dx (f r) (r/L,x)) := by
  rw [hamiltonian_eq hε hL hr,area_action ε hL hr hφ hγ h hf hg]
  rfl

#print axioms area_param
#print axioms area_param_deriv
#print axioms area_action
#print axioms field_deriv
#print axioms trajectory
#print axioms canonical
#print axioms hamiltonian
#print axioms hamiltonian_eq
#print axioms canonical_action

end ADM.Gowdy.ArealAction
