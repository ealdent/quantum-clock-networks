import TorusDefectPull

/-! # Transport of the physical Hamiltonian without a bound on particle number -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift Charge.occupationLaw Charge.omitted Charge.outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite MeasureTheory
variable (w : AllMode → ℝ) (θ : ℝ)

theorem turn_cont : Continuous (turn w θ) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem turn_inv {f : Labels → ℝ} {m : AllMode → ℝ} (hi : Invariant m f) :
    Invariant m (f ∘ turn w θ) := by
  intro t y
  have he : turn w θ (turn m t y) = turn m t (turn w θ y) := by
    funext i
    exact mul_left_comm _ _ _
  rw [Function.comp_apply,he,hi t,Function.comp_apply]

variable (f : Labels → ℝ) (hf : Measurable f) {C : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hi : ∀ m, Invariant (AntiWick.Infinite.component m) f)

theorem conjugate (x : ↥neutral) :
    rotation w θ (physical f hf hb hi x) =
    physical (f ∘ turn w θ) (hf.comp (turn_cont w θ).measurable) (fun z => hb (turn w θ z))
      (fun m => turn_inv w θ (hi m)) (rotation w θ x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨y,rfl⟩ : ∃ v, y = rotation w θ v := ⟨_,(cancel w θ y).symm⟩
  rw [(rotation w θ).inner_map_map]
  change ⟪y.val,operator f hf hb x.val⟫_ℂ =
    ⟪(rotation w θ y).val,operator (f ∘ turn w θ) (hf.comp (turn_cont w θ).measurable)
       (fun z => hb (turn w θ z)) (rotation w θ x).val⟫_ℂ
  rw [operator_inner,operator_inner,← law_integral_turn w θ]
  apply integral_congr_ae
  filter_upwards [rotation_ae w θ x,rotation_ae w θ y] with z hx hy
  rw [hx,hy]
  rfl

theorem commutator {K : ℝ} (h : ∀ z, |f (turn w θ z) - f z| ≤ K) (x : ↥neutral) :
    ‖rotation w θ (physical f hf hb hi x) - physical f hf hb hi (rotation w θ x)‖ ≤ K*‖x‖ := by
  rw [conjugate]
  have he := physical_distance (f ∘ turn w θ) (hf.comp (turn_cont w θ).measurable)
    (fun z => hb (turn w θ z)) (fun m => turn_inv w θ (hi m)) f hf hb hi h
  simpa only [ContinuousLinearMap.sub_apply,LinearIsometry.norm_map] using
    ContinuousLinearMap.le_of_opNorm_le _ he (rotation w θ x)

#print axioms conjugate
#print axioms commutator

end ADM.Quantum.TorusAtlas.Clip.Defect
