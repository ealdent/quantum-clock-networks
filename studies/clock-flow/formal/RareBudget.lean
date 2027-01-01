import ClockFlow.RareUpper

/-! Budget allocation in a two-dimensional example, and decay of
the finite upper error. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

open Set Filter Topology

def depth (t : ℝ) := (1+t)^2/(4*t)

structure Model (E s t H : ℝ) : Prop where
  large : 64 ≤ E
  pos : 0 ≤ s
  filter : t=eps s
  choose : E=1+s/(1+t)
  high : H=depth t

theorem choose (e : 64 ≤ E) : ∃ s, Model E s (eps s) (depth (eps s)) := by
  let f (s : ℝ) := 1+s/(1+eps s)
  have d : Continuous f := by unfold f eps; fun_prop (disch := intro; positivity)
  have z : f 0 ≤ E := by simp [f]; linarith
  have t : E ≤ f (2*E) := by
    have k := small (by linarith : 0 ≤ 2*E)
    have j : E ≤ 2*E/(1+eps (2*E)) := by
      rw [le_div_iff₀ (by have := eps_pos (2*E); positivity)]
      nlinarith
    unfold f
    linarith
  obtain ⟨s,k,h⟩ := intermediate_value_Icc (by linarith : 0 ≤ 2*E) d.continuousOn
    (show E ∈ Icc (f 0) (f (2*E)) from ⟨z,t⟩)
  exact ⟨s,e,k.1,rfl,h.symm,rfl⟩

namespace Model
variable (l : Model E s t H)
include l

theorem positive : 0 < t := l.filter.symm ▸ eps_pos _
theorem sum : s=(E-1)*(1+t) := by
  have h := l.choose
  have k := l.positive
  rw [h]
  field_simp
  ring

theorem tiny : t * exp (E-1) ≤ 1 := by
  rw [l.filter,eps,← exp_add,exp_le_one_iff]
  nlinarith [l.sum,l.large,l.positive]

theorem little : t ≤ 1/128 := by
  have u := (range l.large).reserve
  have h : 128 ≤ exp (E-1) := by nlinarith [l.large]
  nlinarith [l.tiny,l.positive]

theorem heat : eps H ≤ 4*t := by
  have k := l.positive
  have j : 1 ≤ H*(4*t) := by
    rw [l.high,depth,div_mul_cancel₀ _ (by positivity)]
    nlinarith
  rw [eps,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [add_one_le_exp H]

theorem heavy : target E-(E-1)^2*t/4 ≤ H := by
  have h := l.positive
  have d := l.large
  have g : exp s-exp (E-1) ≥ (E-1)*exp (-(E-1)*t) := by
    have y := mul_le_mul_of_nonneg_left (add_one_le_exp ((E-1)*t)) (exp_pos (E-1)).le
    have a : E-1+(E-1)*t=s := by linarith [l.sum]
    rw [mul_add,← exp_add,a,mul_one] at y
    have k : exp (E-1)*t=exp (-(E-1)*t) := by
      rw [l.filter,eps,← exp_add]
      congr 1
      rw [← eps,← l.filter]
      linarith
    rw [mul_left_comm] at y
    linarith only [y,congrArg (fun v => (E-1)*v) k]
  have z : 4*H=exp s+2+t := by
    rw [l.high,depth]
    have k : t*exp s=1 := by rw [l.filter,recover]
    field_simp
    linarith
  unfold target
  linarith only [z,g,h,mul_le_mul_of_nonneg_left (add_one_le_exp (-(E-1)*t))
    (show 0 ≤ E-1 by linarith)]

end Model

theorem negligible : Tendsto margin atTop (𝓝 0) := by
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/2) (by norm_num)).comp
    (tendsto_atTop_mono (show (fun x : ℝ => x) ≤ fun x => x+2 by intro x; simp) tendsto_id)
  convert t.const_mul (1000*exp (3/2)) using 1
  · ext x
    simp only [margin,size,Function.comp_apply,Real.rpow_two]
    rw [show √(exp (x-1))=exp ((x-1)/2) by
      rw [sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,← exp_add]; congr 1; ring]
    rw [div_eq_mul_inv,← exp_neg,show -((x-1)/2)=3/2+-(1/2)*(x+2) by ring,exp_add]
    ring
  · simp

end ClockFlow.Rare
