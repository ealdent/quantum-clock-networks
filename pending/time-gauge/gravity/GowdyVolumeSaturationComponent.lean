import GowdyVolumeSaturationBase

/-! # Rigidity of local graph pairs supported on one component -/
noncomputable section
namespace ADM.Gowdy.VolumeSaturation
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeMult VolumeLocal
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)

variable {X Y : Data G}

theorem top_zero_iff : top G X = 0 ↔ ∀ᵐ b : ℝ, (X.val b).ofLp.1 = 0 := by
  have h := top_ae G X
  constructor
  · intro hx
    rw [hx] at h
    change ⇑(0 : Kin (Fibre E F)) =ᵐ[volume] _ at h
    filter_upwards [h,Lp.coeFn_zero (Fibre E F) 2 (volume : Measure ℝ)] with b hb hz
    rw [hz,Pi.zero_apply] at hb
    exact congrArg (fun z : Fibre E F => z.ofLp.1) hb.symm
  · intro hx
    apply Subtype.ext
    change (top G X).val = (0 : Kin (Fibre E F))
    apply Lp.ext
    filter_upwards [h,hx,Lp.coeFn_zero (Fibre E F) 2 (volume : Measure ℝ)] with b hb hx' hz
    rw [hb,hx',hz,Pi.zero_apply]
    rfl

theorem top_self_iff : top G X = X ↔ ∀ᵐ b : ℝ, (X.val b).ofLp.2 = 0 := by
  have h := top_ae G X
  constructor
  · intro hx
    rw [hx] at h
    filter_upwards [h] with b hb
    exact congrArg (fun z : Fibre E F => z.ofLp.2) hb
  · intro hx
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [h,hx] with b hb hx'
    rw [hb,← hx']
    rfl

theorem zero_of_top_zero (h : Local G X Y) (hx : top G X = 0) (hy : top G Y = 0) :
    X = 0 := by
  have he : top G Y = Y := by
    apply (top_self_iff G).mpr
    filter_upwards [(top_zero_iff G).mp hx,h.1] with b hb hy'
    rw [hy',hb,map_zero,smul_zero]
  exact local_zero G ((he.symm.trans hy) ▸ h)

theorem zero_of_top_self (hinj : ∀ᵐ b : ℝ, Function.Injective (G.B b))
    (h : Local G X Y) (hx : top G X = X) (hy : top G Y = Y) : X = 0 := by
  have hs : ((Real.sqrt α : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr α_pos).ne')
  rw [← hx]
  apply (top_zero_iff G).mpr
  filter_upwards [hinj,h.1,(top_self_iff G).mp hy] with b hb he hy'
  apply hb
  rw [map_zero]
  exact (smul_eq_zero.mp (he.symm.trans hy')).resolve_left hs

#print axioms top_zero_iff
#print axioms top_self_iff
#print axioms zero_of_top_zero
#print axioms zero_of_top_self

end ADM.Gowdy.VolumeSaturation
