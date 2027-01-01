import ClockFlow.PhaseRate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The phase derivative is the raw occupation weight. Positive and
negative probes jointly certify a nonsingular calibration band. -/
noncomputable section
namespace ClockFlow.Fine
open Real Finset Scale
variable {x a z h : ℝ}

def den (h z : ℝ) := (1+h)^2+z^2
def demand (h z : ℝ) := turn ((1+h)/z) + turn ((1-h)/z)
def excess (h z : ℝ) := 1/den h z + 1/den (-h) z - 2/(1+z^2)
def load2 (h z : ℝ) := h^2+z^2

theorem den_pos (p : 0 < z) (h : ℝ) : 0 < den h z :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos p)

theorem real_slope (p : 0 < z) (a : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => turn (a + 1/(z*y))) (z/den (a*z*x) (z*x)) x := by
  have pos : z*x ≠ 0 := mul_ne_zero p.ne' hx
  have r := ((hasDerivAt_const x a).add ((hasDerivAt_const x (1:ℝ)).div
    ((hasDerivAt_id' x).const_mul z) pos)).arctan
  convert (hasDerivAt_const x (π/2)).sub r using 1
  simp only [den,mul_one,zero_mul,zero_add,zero_sub,Pi.add_apply,Pi.div_apply]
  field_simp
  ring

theorem band_iff (p : 0 < z) : demand h z ≤ π/2 ↔ load2 h z ≤ 1 := by
  let r := (1+h)/z
  let t := (1-h)/z
  have pair : turn r + turn t < π := by
    apply pair_turn.mpr
    unfold r t
    rw [← add_div,show 1+h+(1-h) = 2 by ring]
    positivity
  have eq : 0 ≤ cos (turn r + turn t) ↔ load2 h z ≤ 1 := by
    rw [cos_add,cot_turn,cot_turn,
      show r*sin (turn r)*(t*sin (turn t)) - sin (turn r)*sin (turn t) =
        (r*t-1)*(sin (turn r)*sin (turn t)) by ring]
    have s (u : ℝ) := sin_pos_of_pos_of_lt_pi (turn_pos u) (turn_lt u)
    rw [mul_nonneg_iff_of_pos_right (mul_pos (s r) (s t)),sub_nonneg]
    unfold r t load2
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos p p)]
    constructor <;> intro q <;> linarith
  change turn r + turn t ≤ π/2 ↔ _
  rw [← eq,← cos_pi_div_two] -- convert zero on the right to a cosine
  exact (strictAntiOn_cos.le_iff_ge
    (show π/2 ∈ Set.Icc (0:ℝ) π from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
    ⟨(add_pos (turn_pos _) (turn_pos _)).le,pair.le⟩).symm

variable {P : Type*} [Fintype P]

theorem joint_guard {H Z : P → ℝ} (p : ∀ i, 0 < Z i)
    (h : (∑ i, demand (H i) (Z i)) ≤ π/2) (i : P) :
    load2 (H i) (Z i) ≤ 1 := by
  exact (band_iff (p i)).mp ((single_le_sum
    (f := fun j => demand (H j) (Z j))
    (fun j _ => (add_pos (turn_pos _) (turn_pos _)).le) (mem_univ i)).trans h)

end ClockFlow.Fine
