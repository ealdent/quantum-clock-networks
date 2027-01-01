import SliceConfidenceHalf
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The analytic weight of two symmetric imaginary-axis intervals -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Set Filter Complex
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000

variable {a b t : ℝ} {z : ℂ}

/-- Principal logs have no cut inside the open right half-plane. -/
def W (a b : ℝ) (z : ℂ) : ℂ :=
  (-I / (Real.pi:ℂ)) * ((log (z+b*I) - log (z-b*I)) - (log (z+a*I) - log (z-a*I)))

/-- Exclude just the four boundary poles. -/
def Regular (a b : ℝ) (z : ℂ) : Prop :=
  z+a*I ≠ 0 ∧ z-a*I ≠ 0 ∧ z+b*I ≠ 0 ∧ z-b*I ≠ 0

theorem plus_re (z : ℂ) (t : ℝ) : (z+t*I).re = z.re := by simp
theorem minus_re (z : ℂ) (t : ℝ) : (z-t*I).re = z.re := by simp

theorem regular_of_pos (a b : ℝ) (hz : 0 < z.re) : Regular a b z := by
  have h {w : ℂ} (he : w.re = z.re) : w ≠ 0 := by
    rintro rfl
    rw [zero_re] at he
    exact hz.ne he
  exact ⟨h (plus_re z a),h (minus_re z a),h (plus_re z b),h (minus_re z b)⟩

theorem slit {w : ℂ} (hw : 0 ≤ w.re) (hn : w ≠ 0) : w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hw.eq_or_lt with hr|hr
  · exact Or.inr (fun hi => hn (Complex.ext hr.symm hi))
  exact Or.inl hr

theorem W_hasDeriv (hz : 0 ≤ z.re) (hr : Regular a b z) :
    HasDerivAt (W a b) ((-I/(Real.pi:ℂ)) *
      ((1/(z+b*I)-1/(z-b*I)) - (1/(z+a*I)-1/(z-a*I)))) z := by
  have hp (u : ℝ) (hn : z+u*I ≠ 0) :=
    ((hasDerivAt_id' z).add_const (u*I)).clog
      (slit (show 0 ≤ (z+u*I).re by rwa [plus_re]) hn)
  have hm (u : ℝ) (hn : z-u*I ≠ 0) :=
    ((hasDerivAt_id' z).sub_const (u*I)).clog
      (slit (show 0 ≤ (z-u*I).re by rwa [minus_re]) hn)
  exact (((hp b hr.2.2.1).fun_sub (hm b hr.2.2.2)).fun_sub
    ((hp a hr.1).fun_sub (hm a hr.2.1))).const_mul _

theorem W_diff (a b : ℝ) (hz : 0 < z.re) : DifferentiableAt ℂ (W a b) z :=
  (W_hasDeriv hz.le (regular_of_pos a b hz)).differentiableAt

theorem W_cont (hz : 0 ≤ z.re) (hr : Regular a b z) : ContinuousAt (W a b) z :=
  (W_hasDeriv hz hr).continuousAt

#print axioms W_hasDeriv
#print axioms W_diff
#print axioms W_cont
end ADM.Slice.Confidence.Harmonic
