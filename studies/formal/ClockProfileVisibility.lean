import Formal.ClockProfileRange

/-!
Incomplete matching between the constant profile and the exact
traveling profile reduces a two-ring fringe. Use variance to bound
that loss. The oscillation frequency and the contrast have limits.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def contrast (n : ℕ) [NeZero n] [Fact (2 < n)] (r : ℝ) :=
  (∑ a, profile n r a)^2 / Circle.multiplicity n

variable (r : ℝ)

theorem variance (z : ℝ) :
    ∑ a, (profile n r a-z)^2 = 1 - contrast n r +
      (Circle.multiplicity n*z-∑ a, profile n r a)^2 / Circle.multiplicity n := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    unit,sum_const,card_univ,nsmul_eq_mul,size,contrast]
  have h := multiplicity_pos n
  field_simp
  ring

theorem contrast_range : 0 < contrast n r ∧ contrast n r ≤ 1 := by
  refine ⟨div_pos (sq_pos_of_pos (profile_sum_pos r)) (multiplicity_pos n),?_⟩
  let m := (∑ a, profile n r a) / Circle.multiplicity n
  have v := sum_nonneg (s:=univ) fun a _ => sq_nonneg (profile n r a - m)
  rw [variance,show Circle.multiplicity n*m = _ from mul_div_cancel₀ _ (multiplicity_pos n).ne',
    sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at v
  exact sub_nonneg.mp v

theorem contrast_error (h : 0 < r) : 1 - contrast n r ≤ ((n:ℝ)*r)^2 := by
  have k (a : Shape n) : (profile n r a - profile n r (start n))^2 ≤
      ((n:ℝ)*r)^2 * (profile n r a)^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (sub_nonneg.mpr (at_least r h a)) _ 2
    have p := profile_bound r h a
    have t := mul_le_mul_of_nonneg_left (at_least r h a) (by positivity : 0 ≤ (n:ℝ)*r)
    linarith
  have d := sum_le_sum (s:=univ) fun a _ => k a
  rw [← mul_sum,unit,mul_one,variance] at d
  exact le_trans (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (multiplicity_pos _).le)) d

def spacing (n : ℕ) [NeZero n] [Fact (2 < n)] := rate n (baseRate n)
def visibility (n : ℕ) [NeZero n] [Fact (2 < n)] := contrast n (baseRate n)

theorem spacing_pos : 0 < spacing n := rate_pos _ base_pos

theorem spacing_bounds : Circle.lower n ≤ spacing n ∧ spacing n ≤ Circle.upper n :=
  ⟨lower _ base_pos,upper _ base_pos⟩

open Filter Topology Real
variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
variable (growth : Tendsto N atTop atTop)
include growth

theorem spacing_limit :
    Tendsto (fun k => (N k:ℝ)^4 * spacing (N k)) atTop (𝓝 (8*π^2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (lower_limit.comp growth)
    (upper_limit.comp growth) (fun k => ?_) (fun k => ?_)
  · exact mul_le_mul_of_nonneg_left spacing_bounds.1 (by positivity)
  exact mul_le_mul_of_nonneg_left spacing_bounds.2 (by positivity)

theorem visibility_limit :
    Tendsto (fun k => visibility (N k)) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1:ℝ))).sub ((correction_limit.comp growth).pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds (fun k => ?_)
    (fun k => (contrast_range _).2)
  exact sub_le_comm.mp (contrast_error _ base_pos)

end ClockNetwork.Resonance
