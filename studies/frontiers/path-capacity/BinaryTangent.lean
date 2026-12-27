import Frontiers.path_capacity.extensions.DominatingPair
import Frontiers.path_capacity.extensions.QubitDeterminant

/-! Optimize a two-term Gaussian sum by the tangent to the binary entropy as a function of four times the variance. -/
namespace ClockStationary
open Real Finset
noncomputable section

open PathQubit
def temp (s : ℝ) := 4 * PathQubit.slope (rad s)

variable {s k : ℝ}

theorem coefficient (h : s ∈ Set.Ioo (0:ℝ) 1) : 2 ≤ temp s := by
  have m := rad_in h
  unfold temp PathQubit.slope
  rw [← mul_div_assoc,le_div_iff₀ (by linarith [m.1])]
  linarith [(ratio_box m).1]

theorem support {t : ℝ} (h : s ∈ Set.Ioo (0:ℝ) 1) (j : t ∈ Set.Icc (0:ℝ) 1) :
    ent t ≤ ent s + temp s * (t-s) / 4 := by
  have m := Set.Ioo_subset_Icc_self h
  unfold temp
  rcases lt_trichotomy s t with p|rfl|p
  · have u := ent_concave.concaveOn.slope_le_of_hasDerivAt m j p (d_ent h)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr p)] at u
    linarith
  · simp
  have u := ent_concave.concaveOn.le_slope_of_hasDerivAt j m p (d_ent h)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr p)] at u
  linarith

theorem softmax {u v Z a b : ℝ} (z : 0 < Z)
    (ha : a = kernel k u / Z) (hb : b = kernel k v / Z) (sum : a+b = 1) :
    log Z = ent (4*a*b) - k*(a*u^2 + b*v^2) := by
  have l {x p : ℝ} (e : p = kernel k x / Z) :
      negMulLog p = p * (k*x^2 + log Z) := by
    simp only [negMulLog_def,e,kernel,log_div (exp_pos _).ne' z.ne',log_exp]
    ring
  rw [← pair_eq sum,l ha,l hb]
  linarith only [congrArg (fun x : ℝ => x * log Z) sum]

theorem binary_envelope (h : s ∈ Set.Ioo (0:ℝ) 1) {u v : ℝ} (e : u+v = 1) :
    log (kernel (temp s) u + kernel (temp s) v) ≤ ent s - temp s * s/4 := by
  let k := temp s
  let Z := kernel k u + kernel k v
  have z : 0 < Z := add_pos (exp_pos _) (exp_pos _)
  let a := kernel k u / Z
  let b := kernel k v / Z
  have x : 0 < a := div_pos (exp_pos _) z
  have y : 0 < b := div_pos (exp_pos _) z
  have t : a+b = 1 := by unfold a b;rw [← add_div];exact div_self z.ne'
  have m : 4*a*b ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,by
    nlinarith [sq_nonneg (a-b),congrArg (fun x : ℝ => x^2) t]⟩
  have c : a*b ≤ a*u^2 + b*v^2 := by
    rw [show a = 1-b by linarith,show v = 1-u by linarith]
    linarith only [sq_nonneg (b-u)]
  have w : 0 ≤ k := (by norm_num : (0:ℝ)≤2).trans (coefficient h)
  change log Z ≤ ent s - k*s/4
  rw [softmax (k := k) (a := a) (b := b) (u := u) (v := v) z rfl rfl t]
  have r : ent (4*a*b) ≤ ent s + k * (4*a*b-s) / 4 := support h m
  linarith only [r,mul_le_mul_of_nonneg_left c w]

end
end ClockStationary
