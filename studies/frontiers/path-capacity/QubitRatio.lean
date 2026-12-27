import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Control the two derivatives needed for the qubit entropy comparison.
The logarithmic ratio is twice the inverse hyperbolic tangent. -/
namespace PathQubit
open Set Real
noncomputable section

def ratio (t : ℝ) := log (1+t) - log (1-t)
def slope (t : ℝ) := ratio t / (4*t)
def rate (t : ℝ) := Real.sqrt (1-t^2) * ratio t / (2*t)

variable {t : ℝ}

theorem d_ratio (l : 0 ≤ t) (r : t < 1) : HasDerivAt ratio (2/(1-t^2)) t := by
  have a : 0 < 1+t := by linarith
  have b : 0 < 1-t := by linarith
  have c : 0 < 1-t^2 := by nlinarith
  have e := (((hasDerivAt_id' t).const_add 1).log a.ne').sub
    (((hasDerivAt_id' t).const_sub 1).log b.ne')
  convert e using 1
  field_simp
  ring

theorem ratio_box (h : t ∈ Ioo (0:ℝ) 1) :
    2*t ≤ ratio t ∧ ratio t < t * (2/(1-t^2)) := by
  obtain ⟨l,r⟩ := h
  have c : ContinuousOn ratio (Icc 0 t) := fun x hx =>
    (d_ratio hx.1 (hx.2.trans_lt r)).continuousAt.continuousWithinAt
  obtain ⟨q,⟨n,k⟩,e⟩ := exists_hasDerivAt_eq_slope ratio (fun s => 2/(1-s^2)) l c
    (fun x hx => d_ratio hx.1.le (hx.2.trans r))
  rw [show ratio 0 = 0 by simp [ratio],sub_zero,sub_zero] at e
  have u : 0 < 1-t^2 := by nlinarith
  have w : 1-t^2 < 1-q^2 := by nlinarith
  have v := u.trans w
  have a : 2 ≤ 2/(1-q^2) := (le_div_iff₀ v).mpr (by nlinarith)
  have b := div_lt_div_of_pos_left (show (0:ℝ) < 2 by norm_num) u w
  rw [e] at a b
  exact ⟨(le_div_iff₀ l).mp a, by rw [mul_comm]; exact (div_lt_iff₀ l).mp b⟩

theorem d_slope (h : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt slope ((t*(2/(1-t^2))-ratio t)/(4*t^2)) t := by
  have a := h.1
  have e := (d_ratio a.le h.2).div ((hasDerivAt_id' t).const_mul 4) (by dsimp;positivity)
  convert e using 1
  field_simp

theorem d_rate (h : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt rate ((2*t-ratio t)/(2*t^2*Real.sqrt (1-t^2))) t := by
  obtain ⟨a,b⟩ := h
  have p : 0 < 1-t^2 := by nlinarith
  have q := Real.sqrt_pos.mpr p
  have z := (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt p.ne'
  have e := (z.mul (d_ratio a.le b)).div ((hasDerivAt_id' t).const_mul 2) (by dsimp;positivity)
  convert e using 1
  norm_num
  field_simp
  rw [Real.sq_sqrt p.le]
  ring

theorem slope_strict : StrictMonoOn slope (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ h => (d_slope h).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioo.interior_eq]
    intro t h
    rw [(d_slope h).deriv]
    exact div_pos (sub_pos.mpr (ratio_box h).2) (by have := h.1; positivity)

theorem rate_anti : AntitoneOn rate (Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun _ h => (d_rate h).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioo.interior_eq]
    exact fun _ h => (d_rate h).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro t h
    rw [(d_rate h).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ratio_box h).1) (by positivity)

end
end PathQubit
