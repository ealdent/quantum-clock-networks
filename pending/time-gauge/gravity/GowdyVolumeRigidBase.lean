import GowdyVolumeVelocityThreshold

/-! # Upper-channel motion and the kernel constraint -/
noncomputable section
namespace ADM.Gowdy.VolumeRigid
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
open VolumeSaturation VolumeVelocity
variable {a b t : ℝ} {x : Kin E}

/-- Look only at the first component of a pair. -/
def read : Data G →L[ℂ] Kin E :=
  ((VolumeLocal.first E F).compLpL 2 volume).comp (image G 0).subtypeL

theorem read_ae (X : Data G) :
    ⇑(read G X) =ᵐ[volume] fun u => (X.val u).ofLp.1 :=
  (VolumeLocal.first E F).coeFn_compLpL X.val

theorem read_ne {X : Data G} (hx : X ≠ 0) (hp : VolumeMult.top G X = X) : read G X ≠ 0 := by
  intro he
  have h := read_ae G X
  rw [he] at h
  apply hx
  rw [← hp]
  apply (top_zero_iff G).mpr
  filter_upwards [h,Lp.coeFn_zero E 2 (volume : Measure ℝ)] with u hu hz
  exact hu.symm.trans hz

def upper (x : Kin E) (t : ℝ) : Kin E := read G (frame G t x)

theorem upper_cont (x : Kin E) : Continuous (upper G x) :=
  (read G).continuous.comp (frame_cont G x)

theorem sum_top (hab : a ≤ b) (hp : ∀ t ∈ Icc a b,
    VolumeMult.top G (frame G t x) = frame G t x) :
    VolumeMult.top G (∫ t in a..b, frame G t x) = ∫ t in a..b, frame G t x := by
  rw [← (VolumeMult.top G).intervalIntegral_comp_comm ((frame_cont G x).intervalIntegrable a b)]
  exact intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact hp)

theorem output_top (ha : VolumeMult.top G (frame G a x) = frame G a x)
    (hb : VolumeMult.top G (frame G b x) = frame G b x) :
    VolumeMult.top G (Complex.I • (frame G b x - frame G a x)) =
      Complex.I • (frame G b x - frame G a x) := by
  rw [map_smul,map_sub,ha,hb]

theorem sum_lower (ha : VolumeMult.top G (frame G a x) = frame G a x)
    (hb : VolumeMult.top G (frame G b x) = frame G b x) :
    ∀ᵐ u : ℝ, G.B u ((∫ t in a..b, upper G x t) u) = 0 := by
  have hh := (top_self_iff G).mp (output_top G ha hb)
  have hs : (Real.sqrt α : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr α_pos).ne'
  unfold upper
  rw [(read G).intervalIntegral_comp_comm ((frame_cont G x).intervalIntegrable a b)]
  filter_upwards [hh,(integral_local G x a b).1,read_ae G (∫ t in a..b, frame G t x)]
    with u h₁ h₂ h₃
  rw [h₃]
  exact (smul_eq_zero.mp (h₂.symm.trans h₁)).resolve_left (inv_ne_zero hs)

#print axioms read_ae
#print axioms read_ne
#print axioms upper_cont
#print axioms sum_top
#print axioms output_top
#print axioms sum_lower

end ADM.Gowdy.VolumeRigid
