import Formal.ClockFluxLimit

/-!
The calibration is only asymptotic. At every finite size the
dimensionless flux per step is strictly below one. The two-wall
conditional law is nonconstant but has positive probability at
every separation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Real

omit [NeZero n] in
theorem several : 1 < Circle.multiplicity n :=
  lt_add_of_pos_left _ (by exact_mod_cast Nat.choose_pos (le_of_lt (Fact.out : 2 < n)))

theorem partial_contrast : visibility n < 1 := by
  by_contra! h
  let r := baseRate n
  let m := (∑ a, profile n r a) / Circle.multiplicity n
  have v : contrast n r = 1 := le_antisymm (contrast_range _).2 h
  have k := variance (n:=n) r m
  rw [v, show Circle.multiplicity n*m = _ from mul_div_cancel₀ _ (multiplicity_pos n).ne',
    sub_self,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at k
  have same (a) : profile n r a = m := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp k a (mem_univ a)))
  have p := positive r (start n)
  rw [same] at p
  have d := profile_eq r (start n)
  simp only [action,pin,same,sub_self,ite_self,sum_const_zero,add_zero] at d
  have a := upper (n:=n) r base_pos
  rw [← mul_right_cancel₀ p.ne' d,le_div_iff₀ (multiplicity_pos _)] at a
  exact (lt_mul_of_one_lt_right (show 0 < r from base_pos) several).not_ge a

theorem nonconstant (b : Bool) (t : ZMod n) :
    law b t (t-1) < law b t t := by
  have p := congrArg Complex.re (phase_cost b (n:=n))
  simp only [Complex.sub_re,Complex.conj_re,Complex.ofReal_re,Complex.re_ofNat] at p
  have hl : (phase b (1:ZMod n)).re < 1 := by linarith [base_pos (n:=n)]
  rw [law,law,sub_sub_cancel,sub_self,phase_zero,Complex.one_re]
  exact div_lt_div_of_pos_right (add_lt_add_left
    (mul_lt_mul_of_pos_left hl (show 0 < visibility n from (contrast_range _).1)) _) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

theorem broad (b : Bool) (t j : ZMod n) : 0 < law b t j ∧ law b t j < 2/(n:ℝ) := by
  have h := phase_unit b (t-j)
  rw [Complex.normSq_apply] at h
  have k : (phase b (t-j)).re^2 ≤ 1 := by nlinarith [sq_nonneg (phase b (t-j)).im]
  have a : 0 < visibility n := (contrast_range _).1
  have u := partial_contrast (n:=n)
  have v : -1 ≤ (phase b (t-j)).re ∧ (phase b (t-j)).re ≤ 1 :=
    ⟨by nlinarith,by nlinarith⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [law]
  exact ⟨div_pos (by nlinarith [v.1]) (by positivity),
    div_lt_div_of_pos_right (by nlinarith [v.2]) (by positivity)⟩

theorem tangent :
    (2*π/n) * (phase false (1:ZMod n)).im < baseRate n := by
  have hn : 2 < (n:ℝ) := by exact_mod_cast (Fact.out : 2 < n)
  have d : 0 < π/n := by positivity
  have a : π/n < π/2 := by
    apply div_lt_div_of_pos_left pi_pos (by norm_num) hn
  have k := lt_tan d a
  rw [tan_eq_sin_div_cos,lt_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith,a⟩)] at k
  have h := sin_pos_of_pos_of_lt_pi d (by linarith)
  rw [exponential,Complex.exp_ofReal_mul_I_im,one_val,Nat.cast_one,
    mul_one_div,mul_div_assoc,sin_two_mul,baseRate]
  linarith only [mul_lt_mul_of_pos_left k h]

theorem flight :
    dockWeight n * (∑ a, profile n (baseRate n) a) ≤ 1 := by
  rw [mul_sum]
  have k := sum_le_sum (s:=univ) fun (i : Shape n) _ =>
    mul_le_mul_of_nonneg_right (at_least (n:=n) (baseRate n) base_pos i) (positive (baseRate n) i).le
  simp only [← sq,unit] at k
  exact k

theorem slower {q : ℕ} [NeZero q] (e : (n:ZMod q) ≠ 0) :
    step n * circulation (joint false n q) < 1 := by
  have p : 0 < dockWeight n := positive ..
  have d := spacing_pos (n:=n)
  have k : baseRate n * dockWeight n ^ 2 ≤ spacing n := by
    have z := mul_le_mul_of_nonneg_left (flight (n:=n)) d.le
    rw [mul_left_comm, show spacing n * _ = _ from sum_rule (n:=n) (baseRate n)] at z
    unfold dockWeight at z ⊢
    linarith
  rw [flux_law false e,step,← div_div,div_mul_eq_mul_div,div_lt_iff₀ d,one_mul]
  refine lt_of_lt_of_le ?_ k
  linarith only [mul_lt_mul_of_pos_right (tangent (n:=n)) (sq_pos_of_pos p)]

end ClockNetwork.Resonance
