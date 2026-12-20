import Formal.ClockToneReadSpin

/-!
A disk around a unit phase contains no zero and bounds
the phase error by an angle in the first quadrant. This
argument handles arbitrary branch cuts of the original phases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}

theorem polar (z : ℂ) : (‖z‖:ℂ) * spin z.arg = z := by
  simpa only [spin,rotation,mul_one] using Complex.norm_mul_exp_arg_mul_I z

theorem vertical (z : ℂ) :
    |sin z.arg| ≤ ‖z-1‖ := by
  have l : (z-1)*spin (-z.arg) = (‖z‖:ℂ) - spin (-z.arg) := by
    calc
      _ = (‖z‖:ℂ)*spin z.arg * spin (-z.arg) - spin (-z.arg) := by
        rw [polar,sub_mul,one_mul]
      _ = _ := by rw [mul_assoc,← add,add_neg_cancel];simp [spin,rotation]
  have h := Complex.abs_im_le_norm ((z-1)*spin (-z.arg))
  rw [norm_mul,unit,mul_one,l,Complex.sub_im,Complex.ofReal_im,(components _).2,
    sin_neg,sub_neg_eq_add,zero_add] at h
  exact h

theorem arc (g : δ ∈ Set.Icc (0:ℝ) (π/2)) (d : ‖z-1‖ < sin δ) :
    0 < ‖z‖ ∧ |z.arg| < δ := by
  have l : |z.re-1| < 1 := by
    simpa only [Complex.sub_re,Complex.one_re] using
      (Complex.abs_re_le_norm _).trans_lt (d.trans_le (sin_le_one _))
  have w : 0 < z.re := by linarith [(abs_lt.mp l).1]
  have j : |z.arg| ≤ π/2 := Complex.abs_arg_le_pi_div_two_iff.mpr w.le
  have b : 0 < ‖z‖ := w.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  refine ⟨b,?_⟩
  apply (strictMonoOn_sin.lt_iff_lt ⟨?_,j⟩ ⟨?_,g.2⟩).mp
  · apply lt_of_le_of_lt _ ((vertical z).trans_lt d)
    rcases le_total 0 z.arg with u|u
    · rw [abs_of_nonneg u];exact le_abs_self _
    rw [abs_of_nonpos u,sin_neg];exact neg_le_abs _
  · linarith [abs_nonneg z.arg,pi_pos]
  linarith [g.1,pi_pos]

theorem disk (g : δ ∈ Set.Icc (0:ℝ) (π/2)) (d : ‖z-spin x‖ < sin δ) :
    ∃ ρ e : ℝ, 0 < ρ ∧ |e| < δ ∧ z = (ρ:ℂ)*spin (x+e) := by
  let w := z*spin (-x)
  have j : spin x * spin (-x) = 1 := by rw [← add,add_neg_cancel];simp [spin,rotation]
  have h : ‖w-1‖ < sin δ := by
    have l : (z-spin x)*spin (-x) = w-1 := by rw [sub_mul,j]
    rwa [← l,norm_mul,unit,mul_one]
  obtain ⟨p,b⟩ := arc g h
  refine ⟨‖w‖,w.arg,p,b,?_⟩
  rw [add_comm,add,← mul_assoc,polar]
  unfold w
  rw [mul_assoc,mul_comm (spin (-x)),j,mul_one]

end ClockNetwork.ToneRead
