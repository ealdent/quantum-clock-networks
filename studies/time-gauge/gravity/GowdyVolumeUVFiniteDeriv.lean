import GowdyVolumeUVProductComp
import GowdyProductSlot
import GowdyVolumeUVSumCut
import GowdyVolumeFlowProduct

/-! # Differentiation of finite tensor cutoffs

Strong continuity and a derivative on the selected word entry suffice
at each site. No derivative of a site operator in operator norm is used.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter Product
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : Vacuum H}

theorem site_entry (f : Word h) (n : ℕ) (W : Op H) :
    site h n W (ket f) = slot f n (W (f.val n)) := by
  rw [← site_slot,slot_self]

theorem site_joint {ι : Type*} [TopologicalSpace ι] (h : Vacuum H) (n : ℕ)
    {V : ι → Op H} (hc : ∀ x, Continuous (fun t => V t x)) :
    Continuous (fun p : ι × Space h => site h n (V p.1) p.2) := by
  apply ArealFree.joint_of_strong (fun t => site h n (V t))
  intro x
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_of_ket h (fun s => site h n (V s)) (site h n (V t)) ?_ x
  intro f
  simp only [site_entry]
  exact ((slot f n).continuous.comp (hc (f.val n))).tendsto t

theorem site_derivative {f : Word h} {n : ℕ} {V : ℝ → Op H} {v : H} {a : ℝ}
    (hd : HasDerivAt (fun b => V b (f.val n)) v a) :
    HasDerivAt (fun b => site h n (V b) (ket f)) (slot f n v) a := by
  simp only [site_entry]
  exact ((slot f n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hd

theorem cutoff_derivative {f : Word h} {U : ℝ → ℕ → Op H} {d : ℕ → H} {a : ℝ}
    (hs : ∀ n x, U a n x = x)
    (hc : ∀ n x, Continuous (fun b => U b n x))
    (hd : ∀ n, HasDerivAt (fun b => U b n (f.val n)) (d n) a)
    (N : ℕ) :
    HasDerivAt (fun b => cutoff h (U b) N (ket f))
      (∑ n ∈ Finset.range N, slot f n (d n)) a := by
  induction N with
  | zero =>
    simp only [VolumeUV.cutoff_empty,Finset.range_zero,Finset.sum_empty]
    exact hasDerivAt_const _ _
  | succ N ih =>
    have hu : U a N = LinearIsometryEquiv.refl ℂ H := LinearIsometryEquiv.ext (hs N)
    have hi : cutoff h (U a) N (ket f) = ket f := by
      rw [cutoff_ket]
      apply congrArg ket
      apply Subtype.ext
      funext n
      simp [change_apply,hs]
    have hsite : HasDerivAt (fun b => site h N (U b N) (cutoff h (U a) N (ket f)))
        (slot f N (d N)) a := by
      rw [hi]
      exact site_derivative (f := f) (n := N) (V := fun b => U b N) (hd N)
    have hstep := VolumeFlow.varying_unitary (fun b => site h N (U b N))
      (site_joint h N (V := fun b => U b N) (hc N)) ih hsite
    simpa only [hu,site_refl,VolumeUV.cutoff_succ,Finset.sum_range_succ] using hstep

#print axioms site_entry
#print axioms site_joint
#print axioms site_derivative
#print axioms cutoff_derivative

end ADM.Gowdy.VolumeUVProduct
