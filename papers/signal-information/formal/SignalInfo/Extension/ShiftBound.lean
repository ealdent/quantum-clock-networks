import SignalInfo.Extension.ShiftSpectral

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {r : ℝ} {X Y : CMat E}

theorem shiftScalar {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (s : y = 0 → w*x = 0) (h : 0 < r) :
    w * (rel (x+r) (y+r) - (x+r) + (y+r)) ≤ w * (rel x y - x + y) := by
  rcases hy.eq_or_lt with e|k
  · rcases mul_eq_zero.mp (s e.symm) with a|a <;> simp [← e,a,rel]
  apply mul_le_mul_of_nonneg_left _ hw
  let t := Real.log (x+r) - Real.log (y+r)
  have u := scalar_tangent x (Real.log y+t) hx
  have v := scalar_tangent r (Real.log r+t) h.le
  rw [Real.exp_add,Real.exp_log k] at u
  rw [Real.exp_add,Real.exp_log h] at v
  have b : (y+r)*Real.exp t = x+r := by
    unfold t
    rw [Real.exp_sub,Real.exp_log (by linarith : 0 < x+r),
      Real.exp_log (by linarith : 0 < y+r),mul_div_cancel₀ _ (by linarith)]
  unfold rel
  change (x+r)*t - _ + _ ≤ _
  linarith

def regularD (x : X.PosSemidef) (y : Y.PosSemidef) (r : ℝ) :=
  if h : 0 < r then shiftedD x y h else relative x y

theorem shiftedLe (x : X.PosSemidef) (y : Y.PosSemidef)
    (s : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) (h : 0 < r) :
    regularD x y r ≤ relative x y := by
  rw [regularD,dif_pos h,shiftSpectral,relativeSpectral]
  exact sum_le_sum fun z _ => shiftScalar (x.eigenvalues_nonneg _) (y.eigenvalues_nonneg _)
    (sq_nonneg _) (weightsSupport x y s z) h

theorem shiftScalarLimit {x y w : ℝ} (hy : 0 ≤ y) (s : y = 0 → w*x = 0) :
    Tendsto (fun r => w * (rel (x+r) (y+r) - (x+r) + (y+r))) (𝓝[>] 0)
      (𝓝 (w * (rel x y - x + y))) := by
  rcases hy.eq_or_lt with e|k
  · rcases mul_eq_zero.mp (s e.symm) with a|a <;> simp [← e,a,rel]
  have c : ContinuousAt (fun r => w * (rel (x+r) (y+r) - (x+r) + (y+r))) 0 := by
    simp only [rel,mul_sub]
    have z : ContinuousAt (fun r => (x+r)*Real.log (x+r)) 0 :=
      (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).continuousAt
    have l : ContinuousAt (fun r => Real.log (y+r)) 0 :=
      (continuousAt_const.add continuousAt_id).log (by simpa using k.ne')
    exact continuousAt_const.mul (((z.sub ((continuousAt_const.add continuousAt_id).mul l)).sub
      (continuousAt_const.add continuousAt_id)).add (continuousAt_const.add continuousAt_id))
  simpa using c.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

theorem shiftedTendsto (x : X.PosSemidef) (y : Y.PosSemidef)
    (s : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) :
    Tendsto (regularD x y) (𝓝[>] 0) (𝓝 (relative x y)) := by
  rw [relativeSpectral]
  exact (tendsto_finset_sum _ fun z _ =>
    shiftScalarLimit (y.eigenvalues_nonneg _) (weightsSupport x y s z)).congr'
    (eventually_mem_nhdsWithin.mono fun r h => by
      rw [regularD,dif_pos (show 0 < r from h),shiftSpectral])

end SignalRead.Extension
