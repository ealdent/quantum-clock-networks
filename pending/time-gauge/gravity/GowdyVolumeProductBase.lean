import GowdyVolumeLocalClosedBase
import GowdyVolumePrimitiveInterval

/-! # Scalar multiplication of local Hilbert primitives

Pairing with a fixed vector reduces the increment law to the inner-product
identity. This also works when the scalar has only a local integral
derivative. All representatives and derivatives are used up to null sets.
-/

noncomputable section
namespace ADM.Gowdy.VolumeLocalClosed
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f h : ℝ → E} {a a' : ℝ → ℂ}

private theorem smul_increment {u : ℝ → E} {v : ℝ → ℂ}
    (hh : ∀ l r, IntervalIntegrable h volume l r)
    (hu : ∀ l r, u r - u l = ∫ t in l..r, h t)
    (ha : ∀ l r, IntervalIntegrable a' volume l r)
    (hv : ∀ l r, v r - v l = ∫ t in l..r, a' t)
    {l r : ℝ} (hi : IntervalIntegrable (fun t => v t • h t + a' t • u t) volume l r) :
    v r • u r - v l • u l = ∫ t in l..r, v t • h t + a' t • u t := by
  apply ext_inner_left ℂ
  intro y
  let L : ℂ →L[ℝ] E := Complex.conjCLE.toContinuousLinearMap.smulRight y
  have hl (c d : ℝ) : IntervalIntegrable (fun t => L (a' t)) volume c d :=
    ⟨L.integrable_comp (ha c d).1, L.integrable_comp (ha c d).2⟩
  have hd (c d : ℝ) : L (v d) - L (v c) = ∫ t in c..d, L (a' t) := by
    rw [L.intervalIntegral_comp_comm (ha c d), ← hv, map_sub]
  have he := (VolumePrimitive.increments hl (u := fun t => L (v t)) hd hh hu l r).2
  have he' : (∫ t in l..r, ⟪y, v t • h t + a' t • u t⟫_ℂ) =
      ⟪y, ∫ t in l..r, v t • h t + a' t • u t⟫_ℂ :=
    (innerSL ℂ y).intervalIntegral_comp_comm hi
  rw [← he', inner_sub_right]
  have hL (z : ℂ) (x : E) : ⟪L z, x⟫_ℂ = z * ⟪y,x⟫_ℂ := by
    change ⟪conj z • y, x⟫_ℂ = _
    rw [inner_smul_left, starRingEnd_self_apply]
  simp only [hL] at he
  simp only [inner_add_right, inner_smul_right]
  rw [he]
  exact intervalIntegral.integral_congr (fun _ _ => add_comm _ _)

theorem HasLocal.smul_local (hx : HasLocal f h) (ha : HasLocal a a') :
    HasLocal (fun t => a t • f t) (fun t => a t • h t + a' t • f t) := by
  obtain ⟨hh, u, hu, huf, hud⟩ := hx
  obtain ⟨hi, v, hv, hva, hvd⟩ := ha
  have hj (l r : ℝ) : IntervalIntegrable (fun t => v t • h t + a' t • u t) volume l r :=
    ((hh l r).continuousOn_smul hv.continuousOn).add
      ((hi l r).smul_continuousOn hu.continuousOn)
  have hy : HasLocal (fun t => v t • u t) (fun t => v t • h t + a' t • u t) :=
    ⟨hj, _, hv.smul hu, EventuallyEq.rfl, fun l r => smul_increment hh hud hi hvd (hj l r)⟩
  refine hy.congr ?_ ?_
  · filter_upwards [huf, hva] with t ht ht' using by rw [ht, ht']
  filter_upwards [huf, hva] with t ht ht' using by rw [ht, ht']

theorem HasLocal.smul (hx : HasLocal f h) (hd : ∀ t, HasDerivAt a (a' t) t)
    (hc : Continuous a') :
    HasLocal (fun t => a t • f t) (fun t => a t • h t + a' t • f t) := by
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  exact hx.smul_local ⟨hc.intervalIntegrable, a, ha, EventuallyEq.rfl, fun l r =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable l r)).symm⟩

#print axioms HasLocal.smul_local
#print axioms HasLocal.smul

end ADM.Gowdy.VolumeLocalClosed
