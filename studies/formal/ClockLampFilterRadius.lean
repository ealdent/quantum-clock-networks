import Formal.ClockLampFilterInteger

/-!
Cross multiplication proves closeness of complex
rationals without floating point division or square roots.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate

def diff (z : Gaussian) (d : ℤ) (w : Gaussian) (e : ℤ) :=
  plus (scale e z) (scale (-d) w)

def Within (z : Gaussian) (d : ℤ) (w : Gaussian) (e M : ℤ) : Prop :=
  sq (diff z d w e) * M^2 ≤ (d*e)^2

instance (z : Gaussian) (d : ℤ) (w : Gaussian) (e M : ℤ) :
    Decidable (Within z d w e M) := by unfold Within; infer_instance

theorem dist {z w : Gaussian} {d e M : ℤ} (a : 0 < d) (b : 0 < e) (m : 0 < M)
    (h : Within z d w e M) : ‖frac z d - frac w e‖ ≤ 1/(M:ℝ) := by
  have f : frac z d - frac w e = frac (diff z d w e) (d*e) := by
    have j : (d:ℂ) ≠ 0 := by exact_mod_cast a.ne'
    have k : (e:ℂ) ≠ 0 := by exact_mod_cast b.ne'
    rw [frac,frac,frac,diff,plus_val,scale_val,scale_val]
    push_cast
    field_simp
    ring
  have q : 0 < (↑(d*e):ℝ) := by positivity
  rw [f,frac,norm_div,Complex.norm_intCast,abs_of_pos q,div_le_div_iff₀ q (by positivity),
    one_mul]
  apply le_of_sq_le_sq _ q.le
  rw [mul_pow,norm_val]
  unfold Within at h
  exact_mod_cast h

end ClockNetwork.LampFilter
