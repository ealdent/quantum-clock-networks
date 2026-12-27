import Frontiers.path_capacity.extensions.ThreeEnergy
import Frontiers.path_capacity.extensions.DialEntropy

/-! The measured spectrum belongs to the actual energy orbit. The
odd and even blocks use a common time step but different populations. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Dial
open Polynomial
def code := chain (7/16) (1/8) (Real.sqrt (7/16*(1/8))*near) (7/16*far)
def dates3 (i : Fin 3) : ℝ := (dates 2 i).val

theorem basic : code.PosSemidef ∧ code.trace = 1 ∧ seriesEntropy code = score := by
  have k : 7/16 + 7/16*far + 1/8 = small + large := by
    unfold small large odd far
    ring
  have f : (7/16+7/16*far)*(1/8)-2*(Real.sqrt (7/16*(1/8))*near)^2 = small * large := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/16*(1/8)),even_product]
    unfold near far product
    ring
  have w : code.charpoly = ∏ i : Fin 3, (X - C (![odd,small,large] i)) := by
    rw [code,PathCode.split _ _ _ _ _ _ k f,
      show 7/16-7/16*far = odd by unfold far odd;ring]
  have t : code.trace = 1 := by norm_num [code,chain,trace,Fin.sum_univ_succ]
  have n (i : Fin 3) : 0 ≤ ![odd,small,large] i := by
    fin_cases i <;> simp <;> linarith [odd_box.1,small_box.1,large_box.1]
  obtain ⟨u,h⟩ := PathCode.spectrum (reflected _ _ _ _) t w n
  refine ⟨u,t,?_⟩
  simpa [code,score,Fin.sum_univ_succ,add_assoc] using h

theorem data : SignalLab.gram weights (clock.vector ∘ dates3) = toComplex code := by
  apply Matrix.ext
  intro i j
  by_cases w : i = j
  · subst j
    rw [SignalLab.diag positive _ (clock.units dates3)]
    fin_cases i <;> rfl
  rw [SignalLab.entries positive,clock.dot,toComplex,Matrix.map_apply]
  have e : clock.amplitude (-(1/2)) = (near:ℂ) := (even _).trans half
  have u : clock.amplitude (-1) = (far:ℂ) := (even _).trans whole
  fin_cases i <;> fin_cases j <;> try exact (w rfl).elim
  all_goals norm_num [dates3,dates,weights,code,chain,half,whole,e,u]
  all_goals
    left
    rw [show Real.sqrt 49 = 7 by rw [show (49:ℝ) = 7^2 by norm_num,Real.sqrt_sq (by norm_num)],
      show Real.sqrt 256 = 16 by rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    norm_num

end Dial
end
end PathClock
