import SliceConeSplitBase
import SliceConeRead

/-! # Ordered weighted-product equation at an arbitrary immersion with signed normal rates -/
noncomputable section
namespace ADM.Slice.Cone
open Pair
open Sample.Binary (cross ratio coord)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1200000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {h : ℝ} {z : Jet}
  {l : Cov} {d w : ι → ℝ}

variable {π : V →L[ℝ] X}

/-- Any continuous left inverse to the spatial jet suffices, and the rates may be signed. -/
theorem read_pull (hh : h ≠ 0) (hz : z ∈ Multi.common F) (he : ∀ k, Ensemble.Pulse F i₀ P h k)
    (hd : ∀ i, d i ≠ 0)
    (hr : ∀ i j, ratio (F j) (F i) z = d i / d j)
    (hw : ∀ i, l ((F i).up z l) = w i)
    (hs : ∀ v, π (z.2 v) = v) :
    weighted Finset.univ P d * weighted Finset.univ P (fun i => w i / d i) =
      weighted Finset.univ P w := by
  apply ContinuousLinearMap.ext
  intro v
  let m : V →L[ℝ] ℝ := l.comp π
  have hm (x : X) : m (z.2 x) = l x := congrArg l (hs x)
  have hl (i j : ι) : m (z.2 (cross (F j) (F i) z l)) = d i * (w j / d j) := by
    rw [hm]
    change l (ratio (F j) (F i) z • (F j).up z l) = _
    rw [map_smul,smul_eq_mul,hr,hw]
    field_simp [hd j]
  have hu := directional hh hz he v m l
  simp only [hl,hm,hw] at hu
  rw [weighted,weighted,weighted,Finset.sum_mul,ContinuousLinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hu.trans ?_)
  · rw [Finset.mul_sum,ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,smul_smul,Complex.ofReal_mul]
  · simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

#print axioms read_pull

end ADM.Slice.Cone
