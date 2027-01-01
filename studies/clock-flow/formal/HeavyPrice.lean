import ClockFlow.HeavyModes

/-! Uniform attenuation on every non-vacuum component, unit mean
energy for a small admixture, and inverse square-root loss on a band. -/
noncomputable section
namespace ClockFlow.Heavy
open Real Cutoff
variable {p L : ℝ}

def damp (p : ℝ) := (exp (-π*p):ℂ)

theorem damp_norm (h : 0 < p) : ‖damp p‖ ≤ 1 := by
  rw [damp,Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) h.le

theorem ceiling (l : 1 ≤ L) (h : 0 < p) :
    exp (-4*L*(p+1/p))^2 ≤ exp (-16*L) := by
  have k : 0 < L := by linarith
  have c : 2 ≤ p+1/p := by
    apply le_of_mul_le_mul_right _ h
    rw [add_mul,div_mul_cancel₀ _ h.ne']
    nlinarith [sq_nonneg (p-1)]
  rw [sq,← exp_add,exp_le_exp]
  nlinarith

theorem invisible (l : 1 ≤ L) (h : 0 < p) (x : Fiber) :
    let m := exp (-4*L*(p+1/p))
    let a := diag (damp p)
    let b := mix (damp (1/p))
    m^2*sqNorm (a (b x)) ≤ exp (-16*L)*sqNorm x ∧
    m^2*sqNorm (b (a x)) ≤ exp (-16*L)*sqNorm x := by
  have z := damp_norm h
  have w := damp_norm (one_div_pos.mpr h)
  constructor
  · exact mul_le_mul (ceiling l h) ((diag_bound z _).trans (mix_bound w x))
      (by unfold sqNorm; positivity) (exp_pos _).le
  · exact mul_le_mul (ceiling l h) ((mix_bound w _).trans (diag_bound z x))
      (by unfold sqNorm; positivity) (exp_pos _).le

def cost (L p : ℝ) := (4*L+π)*(p+1/p)
def weight (L : ℝ) := 1/(24*L)

theorem one_unit (l : 1 ≤ L) (h : 2/3 ≤ p) (k : p ≤ 3/2) :
    0 < weight L ∧ weight L ≤ 1 ∧ weight L * cost L p ≤ 1 := by
  have g : 0 < L := by linarith
  have u : 0 < p := by linarith
  have a : p+1/p ≤ 3 := by
    have c : 1/p ≤ 3/2 := by rw [div_le_iff₀ u]; linarith
    linarith
  unfold cost weight
  refine ⟨by positivity,by rw [div_le_iff₀ (by positivity)]; linarith,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 4*L+π), pi_le_four]

theorem price (l : 1 ≤ L) (h : 2/3 ≤ p) (k : p ≤ 3/2) (x : Fiber) :
    weight L*sqNorm x ≤
    weight L*sqNorm (diag (cis (π*p)) (mix (cis (-(π/p))) x) -
      mix (cis (-(π/p))) (diag (cis (π*p)) x)) :=
  mul_le_mul_of_nonneg_left (visible h k x) (one_unit l h k).1.le

end ClockFlow.Heavy
