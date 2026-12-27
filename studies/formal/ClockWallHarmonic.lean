import Formal.ClockWallNormal

/-!
The first harmonic along each simultaneous orbit is orthogonal to every
ground wave. Its phase changes only the hidden color factor at a given
wall position.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def harmonic (n q : ℕ) [NeZero n] [NeZero q] (r : Index n q) :=
  ZMod.stdAddChar ((orbits n q).symm r).2

omit [Fact (2 < n)] in
theorem tone (a : ZMod (n.gcd q)) :
    strands (harmonic n q) a = ZMod.stdAddChar := by
  funext t; simp [strands,harmonic]

omit [Fact (2 < n)] in
theorem amplitude (r : Index n q) : Complex.normSq (harmonic n q r) = 1 := harmonic_unit _

omit [Fact (2 < n)] in
theorem harmonic_mass : weight (harmonic n q) = (n:ℝ) * q := by
  simp [weight,amplitude,Index,ZMod.card]

theorem harmonic_energy :
    kinetic (harmonic n q) = weight (harmonic n q) * baseRate (n.lcm q) := by
  rw [kinetic_strands,norm_strands,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [tone,first_weight]
  simp [weight,harmonic_unit,ZMod.card]

theorem tone_min (g : Labels n q) :
    weight (harmonic n q) ≤ weight (fun r => harmonic n q r - repeatAt g r) := by
  rw [norm_strands,norm_strands]
  refine sum_le_sum fun a _ => ?_
  rw [subtraction,tone]
  have k : dot (fun _ : ZMod (n.lcm q) => (1:ℂ)) ZMod.stdAddChar = 0 := by
    simp only [dot,map_one,one_mul,first_sum]
  simpa only [mul_one] using (normal_iff _ _).mp k (g a)

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0)
include e

theorem trial_normal : normal F h (history F h (harmonic n q)) := by
  rw [no_projection F h e]
  intro g
  have z : (fun p x => history F h (harmonic n q) p x - zeroMap F h q g p x) =
      history F h (fun r => harmonic n q r - repeatAt g r) := by
    funext p x
    change history _ _ _ _ _ - history F h (repeatAt g) p x = _
    simp only [history,assemble,profile,lift]
    split_ifs <;> ring
  rw [sqDistance,z,history_mass F h e,history_mass F h e]
  exact mul_le_mul_of_nonneg_left (tone_min g) (multiplicity_pos _).le

def high (n q : ℕ) := baseRate (n.lcm q) / Circle.multiplicity n
def low (n q : ℕ) := high n q / (1 + n * baseRate (n.lcm q))

theorem trial_cost :
    joint F h (history F h (harmonic n q)) / mass (history F h (harmonic n q)) = high n q := by
  have p := multiplicity_pos n
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have b : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [history_energy F h e,history_mass F h e,harmonic_energy,harmonic_mass,high]
  field_simp

end ClockNetwork.Wall
