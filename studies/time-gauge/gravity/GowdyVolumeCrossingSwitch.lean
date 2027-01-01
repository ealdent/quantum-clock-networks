import GowdyVolumeCrossingCovariant
import GowdyHistoryQuotient

/-! # A unitary change from area histories to evolution in geometric log volume -/
noncomputable section
namespace ADM.Gowdy.VolumeCrossing
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

open ArealFree (W W_ae W_mul W_shift W_joint)

omit [CompleteSpace E] in
theorem phase_comp (r s : ℝ) (x : Kin E) :
    W 0 r (W 0 s x) = W 0 (r+s) x := by
  rw [W_mul,mul_zero,zero_mul,sub_zero,zero_div,Weyl.phase_zero,one_smul,add_zero]

/-- Log volume is now the clock. Its evolution depends only on displacements.
The interaction is encoded in the observable of orbit area. -/
def byVolume : Dynamics (Kin E) where
  U c d := W 0 (c-d)
  self c x := by rw [sub_self,W_shift,shift_zero]
  comp a b c x := by rw [phase_comp,show b-c+(a-b)=a-c by ring]
  joint := by
    have hc : Continuous (fun z : ℝ × ℝ × Kin E => ((0:ℝ),z.1-z.2.1,z.2.2)) :=
      continuous_const.prodMk ((continuous_fst.sub continuous_snd.fst).prodMk continuous_snd.snd)
    have ht := (W_joint (E := E)).comp hc
    exact ht

omit [CompleteSpace E] in
theorem volume_rate (c d : ℝ) {x z : Kin E} (h : ∀ᵐ k : ℝ, (k:ℂ) • x k = z k) :
    HasDerivAt (fun r => byVolume.U c r x) ((-Complex.I) • byVolume.U c d z) d := by
  have hs : HasDerivAt (fun r => c-r) (-1) d :=
    (hasDerivAt_id' d).const_sub c
  refine ((VolumeShift.boost_derivative h (c-d)).scomp d hs).congr_deriv ?_
  rw [neg_smul,one_smul,neg_smul]
  rfl

abbrev PhysicalSpace := (history A).Reduced

def view (c : ℝ) : PhysicalSpace A ≃ₗᵢ[ℂ] Kin E :=
  ((history A).read 0).trans (W 0 (-c))

theorem view_apply (c : ℝ) (z : PhysicalSpace A) :
    view A c z = W 0 (-c) ((history A).read 0 z) := rfl

theorem view_move (c d : ℝ) (z : PhysicalSpace A) :
    byVolume.U c d (view A c z) = view A d z := by
  change W 0 (c-d) (view A c z) = _
  rw [view_apply,view_apply,phase_comp,show c-d + -c = -d by ring]

theorem view_law (c : ℝ) (z : PhysicalSpace A) :
    (crossing A 0).μ (view A c z) = (crossing A c).μ ((history A).read 0 z) := by
  have h := law_move A c (-c) ((history A).read 0 z)
  rw [add_neg_cancel] at h
  exact h

theorem reciprocal (c b : ℝ) (z : PhysicalSpace A) :
    (crossing A 0).μ (view A c z) (Iic b) =
      ArealWindow.law (ArealFourier.fourier ((history A).read b z)) (Ioi c) := by
  rw [view_law,crossed_by,slice_apply,(history A).read_transport]

#print axioms phase_comp
#print axioms byVolume
#print axioms volume_rate
#print axioms view
#print axioms view_move
#print axioms view_law
#print axioms reciprocal

end ADM.Gowdy.VolumeCrossing
