import Frontiers.path_capacity.extensions.Spectrum

/-! Reflection symmetry splits a three-point code into an odd eigenvector
and a 2×2 even block. The proof works directly with the characteristic
polynomial so no numerical eigenvectors are needed. -/
namespace PathCode
open Real Matrix Polynomial Finset SignalInfo
noncomputable section

def chain (a p b c : ℝ) : RMat (Fin 3) := !![a,b,c;b,p,b;c,b,a]

theorem reflected (a p b c : ℝ) : (chain a p b c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chain]

theorem factor (a p b c : ℝ) :
    (chain a p b c).charpoly =
      (X - C (a-c)) * (X^2 - C (a+c+p)*X + C ((a+c)*p-2*b^2)) := by
  have e : (0 : Fin 3) ≠ 2 := by decide
  have f : (1 : Fin 3) ≠ 2 := by decide
  rw [Matrix.charpoly,Matrix.det_fin_three]
  simp [chain,map_ofNat,e,e.symm,f,f.symm]
  ring

theorem split (a p b c x y : ℝ) (tr : a+c+p = x+y) (dt : (a+c)*p-2*b^2 = x*y) :
    (chain a p b c).charpoly = ∏ i : Fin 3, (X - C (![a-c,x,y] i)) := by
  rw [factor,tr,dt]
  rw [Fin.prod_univ_three,map_add,map_mul]
  change _ = (X-C (a-c))*(X-C x)*(X-C y)
  ring

def bridge := Real.sqrt (ends * middle) * near
def code := chain ends middle bridge (ends * overlap)

theorem positive_weights : 0 < ends ∧ 0 < middle := by norm_num [ends,middle]

theorem sum_weights : 2*ends + middle = 1 := by unfold ends; ring

theorem product : low * high = ends * middle * (overlap-far) := by
  have h := gap_eq
  unfold discr at h
  unfold low high
  linear_combination -h / 4

theorem block_det : (ends + ends * overlap) * middle - 2 * bridge^2 = low * high := by
  obtain ⟨a,b⟩ := positive_weights
  rw [product,twice,bridge,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem spectrum3 : code.PosSemidef ∧ seriesEntropy code = three := by
  have r : ends+ends*overlap+middle = low+high := by
    unfold low high remTrace oddVal
    linear_combination sum_weights
  have e : code.charpoly = ∏ i : Fin 3, (X - C (![oddVal,low,high] i)) := by
    rw [code,split _ _ _ _ _ _ r block_det,oddVal,mul_sub,mul_one]
  have t : code.trace = 1 := by
    simp [trace,Fin.sum_univ_succ,code,chain]
    linarith [sum_weights]
  have n (i : Fin 3) : 0 ≤ ![oddVal,low,high] i := by
    fin_cases i <;> simp <;> linarith [odd_box.1,low_box.1,high_box.1]
  obtain ⟨u,h⟩ := spectrum (reflected _ _ _ _) t e n
  refine ⟨u,?_⟩
  simpa [Fin.sum_univ_succ,three,add_assoc] using h

end
end PathCode
