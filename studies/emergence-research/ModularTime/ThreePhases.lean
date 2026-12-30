import ModularTime.TwoRates

/-! A positive law on exactly three integer indices with zero first
circular moment at the irrational phase 2π √2. -/
namespace ModularTime.Returns
open Set Real Finset
open scoped ComplexConjugate
noncomputable section
variable {a s t : ℝ}

def index : Fin 3 → ℤ := ![0,1,-1]

def weights : Fin 3 → ℝ :=
  ![-cos angle / (1-cos angle),1/(2*(1-cos angle)),1/(2*(1-cos angle))]

theorem negative : cos angle < 0 := by
  have h : 5/4 < √(2:ℝ) := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have k : √(2:ℝ) < 7/4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [show angle = 2*π*(√2-1)+2*π by unfold angle; ring, cos_add_two_pi]
  exact cos_neg_of_pi_div_two_lt_of_lt
    (by nlinarith [mul_pos pi_pos (sub_pos.mpr h)])
    (by nlinarith [mul_pos pi_pos (sub_pos.mpr k)])

theorem weights_pos (i : Fin 3) : 0 < weights i := by
  have u : 0 < 1-cos angle := by linarith [negative]
  have k := neg_pos.mpr negative
  fin_cases i
  · exact div_pos k u
  · exact div_pos one_pos (mul_pos (by norm_num) u)
  exact div_pos one_pos (mul_pos (by norm_num) u)

theorem weights_total : ∑ i, weights i = 1 := by
  have u : 0 < 1-cos angle := by linarith [negative]
  simp [Fin.sum_univ_three,weights]
  field_simp
  ring

def wave (i : Fin 3) := phase (angle * index i)

theorem cancels : (∑ i, (weights i : ℂ) * wave i) = 0 := by
  have eq : phase angle + conj (phase angle) = 2*(cos angle:ℂ) := by
    simp [phase,Complex.add_conj,Complex.exp_ofReal_mul_I_re]
  have u : 0 < 1-cos angle := by linarith [negative]
  have m : 1-(cos angle:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  simp [-Complex.ofReal_cos,Fin.sum_univ_three,wave,weights,index,phase_neg,show phase 0 = 1 by simp [phase]]
  field_simp
  linear_combination eq

def layer (b : Bool) (i : Fin 3) := if b then wave i else 1

theorem layer_sum (b c : Bool) :
    ∑ i, (weights i:ℂ) * (layer b i * conj (layer c i)) = if b = c then 1 else 0 := by
  have s : (∑ i, (weights i:ℂ)) = 1 := by rw [← Complex.ofReal_sum,weights_total];norm_num
  cases b <;> cases c
  · simpa [layer] using s
  · have t := congrArg (starRingEnd ℂ) cancels
    simpa [layer] using t
  · simpa [layer] using cancels
  have q (i) : wave i * conj (wave i) = 1 := by rw [mul_comm];exact neutral _
  simpa [layer,q] using s

end
end ModularTime.Returns
