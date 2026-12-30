import ModularTime.ThreeCoordinates

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace Device
variable (A : Device H)

/-- An ordered list of (elapsed duration, answer), latest at the head. -/
def trajectory : List (ℝ × Bool) → H
  | [] => A.g
  | (t,b)::l => A.leg b (A.U t (trajectory l))

def simulate : List (ℝ × Bool) → Triple
  | [] => (1,0,0)
  | (t,b)::l => choose b (turn t (simulate l))

variable {A}

theorem Ideal.all (k : A.Ideal) (l : List (ℝ × Bool)) :
    A.trajectory l = A.vector (simulate l) := by
  induction l with
  | nil => exact A.input.symm
  | cons v l ih =>
    obtain ⟨t,b⟩ := v
    rw [trajectory,ih,k.travel,k.answer,simulate]

/-- The maximum randomized score fixes all later joint probabilities,
with no dimension parameter and no finite-support hypothesis. -/
theorem Spectral.predict (h : A.Spectral μ) (s : score A.diff A.reward = 1/4)
    (l : List (ℝ × Bool)) :
    ‖A.trajectory l‖^2 =
      ‖(simulate l).1‖^2 + ‖(simulate l).2.1‖^2 + ‖(simulate l).2.2‖^2 := by
  have k := h.ideal s
  rw [k.all,k.isometry]

theorem Ideal.elapsed (k : A.Ideal) (t : ℝ) :
    A.diff t = (1-cos (π*t))/2 := by
  rw [A.difference,k.half,k.gram,Complex.ofReal_re,signal]
  ring

theorem Ideal.reward_mean (k : A.Ideal) : avg A.reward = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [in_draw] with t ht
  rw [A.reward_norm,residual,k.seed t ⟨ht.1.le,ht.2⟩,sub_self,norm_zero]
  simp

theorem Ideal.optimal (k : A.Ideal) : score A.diff A.reward = 1/4 := by
  have h (t s : ℝ) :
      (A.diff (t+s)-A.diff |t-s|)/4 = (1/4*sin (π*t))*sin (π*s) := by
    have d : cos (π*|t-s|) = cos (π*(t-s)) := by
      rcases le_total 0 (t-s) with u|u
      · rw [abs_of_nonneg u]
      rw [abs_of_nonpos u,mul_neg,cos_neg]
    rw [k.elapsed,k.elapsed,d,mul_add π t s,mul_sub π t s,cos_add,cos_sub]
    ring
  rw [score,k.reward_mean,zero_div,sub_zero,mismatches]
  simp_rw [h,avg_mul,avg_sin,sine_pi]
  simp_rw [show ∀ t, 1/4*sin (π*t)*top = (1/4*top)*sin (π*t) from fun t => by ring]
  rw [avg_mul,avg_sin,sine_pi]
  have d := top_pos
  field_simp

theorem Spectral.exactly (h : A.Spectral μ) :
    score A.diff A.reward = 1/4 ↔ A.Ideal := ⟨h.ideal,Ideal.optimal⟩

end Device

end ModularTime.SpectrumTest

