import ExpandingVolume

/-! # Sharp threshold for a damped scalar branch -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def rateH (c : ℝ) := -3*c/8

def exponentH (c m : ℝ) : ℂ := -((m:ℂ) + Complex.I * rateH c)/2

def riccati (c κ : ℝ) (z : ℂ) :=
  ((κ/2:ℝ):ℂ) + z * (Complex.I * (c:ℂ) * (3/4)) - 2*z^2

variable (c κ m : ℝ)

theorem Branch.rate {Λ c : ℝ} (h : Branch Λ c) : rateH c ^ 2 = 3*Λ/4 := by
  unfold rateH
  unfold Branch at h
  linarith

theorem exp_re : (exponentH c m).re = -m/2 := by
  rw [exponentH,div_eq_mul_inv]
  simp [Complex.mul_re]
  ring

theorem exp_im : (exponentH c m).im = -rateH c/2 := by
  rw [exponentH,div_eq_mul_inv]
  simp [Complex.mul_im]
  ring

theorem root_eval :
    riccati c κ (exponentH c m) = (((κ-rateH c^2-m^2)/2:ℝ):ℂ) := by
  simp only [riccati,exponentH,rateH,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination (9*(c:ℂ)^2/128) * Complex.I_sq

theorem root_iff (z : ℂ) (hz : z.re < 0) :
    riccati c κ z = 0 ↔ ∃ m : ℝ, 0 < m ∧ κ = m^2 + rateH c^2 ∧ z = exponentH c m := by
  constructor
  · intro h
    have j := congrArg Complex.im h
    simp only [riccati,pow_two,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,Complex.zero_im] at j
    norm_num at j
    have e : z = exponentH c (-2*z.re) := by
      apply Complex.ext
      · rw [exp_re]; ring
      · rw [exp_im,rateH]
        apply mul_left_cancel₀ (ne_of_lt hz)
        linarith
    have k := (congrArg (riccati c κ) e.symm).trans h
    rw [root_eval,Complex.ofReal_eq_zero] at k
    exact ⟨_,by linarith,by linarith,e⟩
  · rintro ⟨m,_,e,rfl⟩
    rw [root_eval,e,add_sub_cancel_right,sub_self,zero_div,Complex.ofReal_zero]

theorem exists_root {Λ : ℝ} (h : Branch Λ c) :
    (∃ z : ℂ, z.re < 0 ∧ riccati c κ z = 0) ↔ 3*Λ/4 < κ := by
  rw [← h.rate]
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨a,g,k,_⟩ := (root_iff c κ z hz).mp e
    linarith [sq_pos_of_pos g]
  · intro k
    obtain ⟨m,hm,he⟩ : ∃ m : ℝ, 0 < m ∧ m^2 = κ - rateH c^2 :=
      ⟨_,Real.sqrt_pos.mpr (sub_pos.mpr k),Real.sq_sqrt (sub_nonneg.mpr k.le)⟩
    refine ⟨exponentH c m,by rw [exp_re]; linarith,?_⟩
    rw [root_eval,he,sub_self,zero_div,Complex.ofReal_zero]

#print axioms Branch.rate
#print axioms exp_re
#print axioms exp_im
#print axioms root_eval
#print axioms root_iff
#print axioms exists_root

end ADM.Quantum.Response
