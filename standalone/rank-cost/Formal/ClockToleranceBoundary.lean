import Formal.ClockToleranceFirst

/-!
After the probability of a double error vanishes,
the best rule follows a line segment. For every radius
between the two endpoints it meets that segment.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

def other (n y : ℝ) := 1-(2*n+1)*y
def path (n y : ℝ) := disk (other n y) y
def root (n q : ℝ) :=
  let c := 2*n+1
  (c-Real.sqrt ((c^2+1)*q-1))/(c^2+1)

variable {n q y : ℝ} (h : 0 < n)
include h
theorem bottom : path n (n/denom n) = kink n := by
  have w : other n (n/denom n) = (n+2)/denom n := by
    unfold other
    field_simp [(denom_pos h).ne']
    unfold denom cap
    ring
  rw [path,w,kink,size,disk,disk,div_pow,div_pow,add_div]

theorem crossing (a : kink n ≤ q) (b : q ≤ 1) :
    ∃ v ∈ Set.Icc 0 (n/denom n), path n v = q := by
  have p : 0 ≤ n/denom n := div_nonneg h.le (denom_pos h).le
  have c : Continuous (path n) := by unfold path other disk;fun_prop
  exact intermediate_value_Icc' p c.continuousOn
    (show q ∈ Set.Icc (path n (n/denom n)) (path n 0) from
      ⟨by rw [bottom h];exact a,by simpa [path,disk,other] using b⟩)

theorem sign (f : y ∈ Set.Icc 0 (n/denom n)) :
    0 ≤ n*other n y-(n+2)*y ∧ 0 < (2*n+1)*other n y-y ∧ 0 ≤ other n y := by
  have g := (le_div_iff₀ (denom_pos h)).mp f.2
  have a : 0 ≤ n*other n y-(n+2)*y := by
    unfold denom cap at g
    unfold other
    linear_combination g
  have b : 0 < other n y := by
    rcases f.1.eq_or_lt with e | e
    · simp [other,← e]
    exact pos_of_mul_pos_right ((show 0 < (n+2)*y by positivity).trans_le (sub_nonneg.mp a)) h.le
  refine ⟨a,?_,b.le⟩
  have z := mul_pos h b
  nlinarith [f.1]

end ClockNetwork.Tolerance
