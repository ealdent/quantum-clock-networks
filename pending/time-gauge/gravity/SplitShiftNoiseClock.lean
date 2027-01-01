import SplitShiftNoiseSpatial
import SplitAxialRate
import SplitDispWaveAlias

/-! # A lower bound from the mean transverse area rate for every Wick block -/
noncomputable section
namespace ADM.Split.ShiftNoise
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Semi (displaced)
variable {n : ℕ}

open AxialData (area meanArea)
open EvenNode (DB blend)
variable {z : Raw n}

private theorem mean_square (f : Cell n → ℝ) :
    (mean n f)^2 ≤ mean n (fun x => (f x)^2) := by
  have h : 0 ≤ mean n (fun x => (f x - mean n f)^2) := by
    rw [mean_eq]
    exact mul_nonneg (inv_nonneg.mpr (count_pos n).le) (sum_nonneg fun x _ => sq_nonneg _)
  have he : (fun x => (f x - mean n f)^2) =
      (fun x => (f x)^2) - (2 * mean n f) • f + (fun _ => (mean n f)^2) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, map_add, map_sub, map_smul, smul_eq_mul, Dispersion.mean_const] at h
  linarith

private theorem area_slots (hz : AxialData.Flat z) (H : Raw n → ℝ) (x : Cell n) :
    2 * (poisson (area x) H z)^2 ≤ gradientSq H z x := by
  let f : Slot → ℝ := fun a => (count n * coord H (x,a,true) z)^2
  have ht : ({(1,1), (2,2)} : Finset Slot) ⊆ univ := subset_univ _
  have h := sum_le_sum_of_subset_of_nonneg (f := f) ht (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (le_trans h (sum_le_sum fun _ _ => le_add_of_nonneg_left (sq_nonneg _)))
  rw [sum_insert (by decide), sum_singleton, hz.area_poisson]
  dsimp only [f]
  nlinarith [sq_nonneg (count n * coord H (x,(1,1),true) z -
    count n * coord H (x,(2,2),true) z)]

theorem area_gradient (hz : AxialData.Flat z) (H : Raw n → ℝ) :
    2 * (poisson meanArea H z)^2 ≤ mean n (gradientSq H z) := by
  rw [hz.meanArea_poisson]
  refine le_trans (mul_le_mul_of_nonneg_left (mean_square _) (by norm_num)) ?_
  rw [← smul_eq_mul, ← map_smul, mean_eq, mean_eq]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (count_pos n).le)
  exact sum_le_sum fun x _ => area_slots hz H x

theorem clock_block (hz : AxialData.Flat z) (d : ℝ) (P : Chart n Slot) (c : ℂ) :
    |d| * |poisson meanArea P.eval z| ≤
      ‖Finite.embed (P.wick (displaced (Fock n) z d) 1 - c • (1 : Repeat.State))‖ := by
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, sq_abs, sq_abs]
  refine le_trans ?_ (gradient_lower z d P c)
  have h := mul_le_mul_of_nonneg_left (area_gradient hz P.eval) (sq_nonneg d)
  linarith

theorem clock (hz : AxialData.Flat z) (d : ℝ) (e : E) (c : ℂ) :
    |d| * |poisson meanArea (e.grid n) z| ≤
      ‖Finite.embed (Semi.raw [.leaf e] d z 1 - c • (1 : Repeat.State))‖ := by
  rw [NodalWick.raw_leaf, ← eval_grid]
  exact clock_block hz d _ c

theorem meanArea_blend (hz : AxialData.Flat z) (r : ℝ) (X : Vec R) :
    poisson meanArea ((blend r X).grid n) z = 0 := by
  rw [← hz.meanArea_spatial X, hz.meanArea_poisson, hz.meanArea_poisson]
  apply congrArg (mean n)
  funext x
  rw [hz.area_poisson, hz.area_spatial, mul_add, ShiftFlow.momentum hz, ShiftFlow.momentum hz]
  simp only [ShiftFlow.strain, Pi.add_apply]
  ring

theorem clock_shift (hz : AxialData.Flat z) (d : ℝ) (e : E) (r : ℝ) (X : Vec R) (c : ℂ) :
    |d| * |poisson meanArea (e.grid n) z| ≤
      ‖Finite.embed (Semi.raw [.leaf e] d z 1 + Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖ := by
  have h := clock_block hz d ((grid n e).plus (grid n (blend r X))) c
  have he : ((grid n e).plus (grid n (blend r X))).eval = e.grid n + (blend r X).grid n := by
    funext x
    rw [Block.eval_plus, eval_grid, eval_grid, Pi.add_apply]
  rw [he, Semi.poisson_add_right (Semi.Smooth.grid _ _) (Semi.Smooth.grid _ _),
    Pi.add_apply, meanArea_blend hz, add_zero, Block.wick_plus, LinearMap.add_apply,
    ← NodalWick.raw_leaf, ← NodalWick.raw_leaf] at h
  exact h

#print axioms area_gradient
#print axioms clock_block
#print axioms clock
#print axioms meanArea_blend
#print axioms clock_shift

end ADM.Split.ShiftNoise
