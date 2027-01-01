import ClockFlow.LineEnergy

/-! The centered sinh test and its conjugate cosh. -/
noncomputable section
namespace ClockFlow.Interval
open Real
variable {s r a b : ℝ}

def sh (s : ℝ) : Field := ⟨fun x => sinh (s*x), by fun_prop⟩
def ch (s : ℝ) : Field := ⟨fun x => cosh (s*x), by fun_prop⟩
def mode (s r : ℝ) : Field := sh s + r • ch s
def partner (s r : ℝ) : Field := ch s + r • sh s

theorem shift_deriv (s x : ℝ) : HasDerivAt (fun y => s*y) s x := by
  simpa using (hasDerivAt_id' x).const_mul s

theorem mode_jet (s r : ℝ) : Jet (mode s r) (s • partner s r) := by
  intro x
  convert ((shift_deriv s x).sinh.add ((shift_deriv s x).cosh.const_mul r)) using 1
  simp [partner,ch,sh]
  ring

theorem partner_jet (s r : ℝ) : Jet (partner s r) (s • mode s r) := by
  intro x
  convert ((shift_deriv s x).cosh.add ((shift_deriv s x).sinh.const_mul r)) using 1
  simp [mode,ch,sh]
  ring

theorem mode_square (s r : ℝ) :
    (s • partner s r)*(s • partner s r) =
       (s^2) • (mode s r*mode s r + (1-r^2) • (1:Field)) := by
  ext x
  simp [mode,partner,ch,sh]
  linear_combination s^2*(1-r^2)*cosh_sq (s*x)

def reserve (s a b r : ℝ) := 1-a-r^2-b*(cosh s+r*sinh s)^2

namespace Reading
variable (L : Reading a b)

def center (s : ℝ) := -L.mean (sh s)/L.mean (ch s)

theorem ch_pos (s : ℝ) : 0 < L.mean (ch s) := by
  have q := L.positive (ch s-1) (fun x _ => by
    simp [ch,one_le_cosh])
  rw [map_sub,L.mean_one] at q
  linarith

theorem centered (s : ℝ) : L.mean (mode s (L.center s)) = 0 := by
  rw [mode,map_add,map_smul,smul_eq_mul,center,div_mul_cancel₀ _ (L.ch_pos s).ne',add_neg_cancel]

theorem test_energy (zero : L.mean (mode s r) = 0) :
    L.form s (mode s r) (s • partner s r) = s^2 * reserve s a b r := by
  rw [form,zero,mode_square,map_smul,map_add,map_smul,L.mass,smul_eq_mul,smul_eq_mul]
  have e : L.mean (mode s r*mode s r) =
      L.ν (mode s r*mode s r) + a*r^2 + b*(sinh s+r*cosh s)^2 := by
    simp [mean,mode,sh,ch]
    ring
  rw [e,reserve]
  linear_combination s^2*b*(1-r^2)*cosh_sq s

theorem valid (hs : 0 < s) (gap : L.Gap s) :
    0 ≤ reserve s a b (L.center s) := by
  have e := gap _ _ (mode_jet s (L.center s))
  rw [L.test_energy (L.centered s)] at e
  exact nonneg_of_mul_nonneg_right e (sq_pos_of_pos hs)

end Reading
end ClockFlow.Interval
