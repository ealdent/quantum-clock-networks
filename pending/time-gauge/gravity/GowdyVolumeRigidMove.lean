import GowdyVolumeRigidKernel
import GowdyVolumeAdvect

/-! # Transport at maximal area speed -/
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

/-- With the upper-order translation term removed, a saturated history must
be rigid translation of its area wavefunction. -/
theorem advected (hP : ∀ u, A.P u = 0) (hab : a < b)
    (hp : ∀ s ∈ Icc a b, VolumeMult.top G (frame G s x) = frame G s x) :
    upper G x b = shift (4/3*(b-a)) (upper G x a) := by
  apply VolumeAdvect.transport (upper_cont G x) hab
  intro s hs
  let X := ∫ r in a..s, frame G r x
  let Y := Complex.I • (frame G s x - frame G a x)
  have ht : VolumeMult.top G X = X :=
    sum_top G hs.1 (fun r hr => hp r ⟨hr.1,hr.2.trans hs.2⟩)
  have hX : (∫ r in a..s, upper G x r) = read G X :=
    (read G).intervalIntegral_comp_comm ((frame_cont G x).intervalIntegrable a s)
  have hY : read G Y = Complex.I • (upper G x s - upper G x a) := by
    unfold Y
    rw [map_smul,map_sub]
    rfl
  rw [hX]
  have h : Local G X Y := integral_local G x a s
  refine h.2.congr (read_ae G X).symm ?_
  have hy := read_ae G Y
  rw [hY] at hy
  filter_upwards [(top_self_iff G).mp ht,hy,
    Lp.coeFn_smul Complex.I (upper G x s - upper G x a)] with u h₁ h₂ h₃
  rw [rate,hP,ContinuousLinearMap.zero_apply,h₁,map_zero,smul_zero,add_zero,smul_zero,
    zero_add,← h₂,h₃,Pi.smul_apply,smul_smul]
  congr 1
  rw [mul_comm Complex.I,mul_assoc,Complex.I_mul_I,mul_neg_one]

#print axioms advected

end ADM.Gowdy.VolumeRigid
