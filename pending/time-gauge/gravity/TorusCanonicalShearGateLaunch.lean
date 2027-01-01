import TorusCanonicalShearGateControl

/-! # TT parity controls the conjugate shear pulse on the Einstein initial slice -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

open MeasureTheory
open AntiWick.Infinite (component operator diagonal diagonal_integrable analyze law
  vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized Controls)
open ADM.Slice.Kick (pulse pulse_norm pulse_inner pulse_unitary pulse_eq_kick pulse_localized
  label_start start)
variable {s c a T ε p h : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width}

open AntiWick (basis basis_left)
open AntiWick.Infinite (ket)

theorem ket_apply (μ ν : AllOcc) (hμ : momentum μ = 0) :
    (ket μ hμ).val ν = if ν = μ then 1 else 0 := by
  change basis AllMode μ ν = _
  rw [← basis_left]
  exact orthonormal_iff_ite.mp (basis AllMode).orthonormal ν μ

theorem Z_ground (i : Site) : Z i vacuum = vacuum := by
  apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  rw [Z_apply,vacuum,ket_apply]
  split
  · rename_i h; subst μ; simp [sign,pairs]
  · exact mul_zero _

/-- Exactly two travelling waves with equal and opposite momenta. -/
theorem S_ground (i : Site) : S i vacuum = ket (push i 0) (push_charge i 0) := by
  apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  have h : toggle i 0 = push i 0 := toggle_up i 0 (by simp [pairs])
  have e : toggle i μ = 0 ↔ μ = push i 0 := by
    rw [← h]
    exact ⟨fun w => by rw [← w,toggle_toggle],fun w => by rw [w,toggle_toggle]⟩
  rw [S_apply,vacuum,ket_apply,ket_apply]
  split <;> split <;> first | rfl | tauto

theorem ground_orthogonal (i : Site) : ⟪vacuum,S i vacuum⟫_ℂ = 0 := by
  rw [S_ground]
  change ⟪basis AllMode 0,basis AllMode (push i 0)⟫_ℂ = 0
  rw [orthonormal_iff_ite.mp (basis AllMode).orthonormal 0 (push i 0)]
  simp [push]

theorem branch_even (i : Site) {x : ↥neutral} (hx : Z i x = x) (U V : End) :
    branch i U V x = U x := by
  have he : evenPair i x = x := by
    rw [evenPair,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,hx]
    module
  rw [branch,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    he,sub_self,map_zero,add_zero]

theorem branch_odd (i : Site) {x : ↥neutral} (hx : Z i x = -x) (U V : End) :
    branch i U V x = V x := by
  have he : evenPair i x = 0 := by
    rw [evenPair,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,hx,add_neg_cancel,smul_zero]
  rw [branch,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    he,sub_zero,map_zero,zero_add]

theorem odd_ground (i : Site) : Z i (S i vacuum) = -(S i vacuum) := by
  have h : Z i * S i = -(S i * Z i) := by rw [anti,neg_neg]
  rw [← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,Z_ground]

/-- Both strengths belong to the preparation. The detector will be independent
of both strengths and of the resulting Einstein solutions. -/
def drive (i : Site) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p q : ℝ) : End :=
  branch i (pulse a ρ j h p) (pulse a ρ j h q)

theorem drive_unit (i : Site) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p q : ℝ) :
    drive i a ρ j h p q ∈ unitary End :=
  branch_unit i (pulse_unitary _ _ _ _ _) (pulse_unitary _ _ _ _ _)
    (pulse_comm i _ _ _ _ _).2 (pulse_comm i _ _ _ _ _).2

theorem drive_zero (i : Site) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p q : ℝ) :
    drive i a ρ j h p q vacuum = pulse a ρ j h p vacuum :=
  branch_even i (Z_ground i) _ _

theorem drive_one (i : Site) (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p q : ℝ) :
    drive i a ρ j h p q (S i vacuum) = S i (pulse a ρ j h q vacuum) := by
  rw [drive,branch_odd i (odd_ground i),← ContinuousLinearMap.mul_apply,
    (pulse_comm i a ρ j h q).1.eq.symm,ContinuousLinearMap.mul_apply]

theorem even_launch (i : Site) (q : Launch u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (p' : ℝ) :
    Localized (Motion.label β ρ γ 0) (fun h => drive i a ρ j h p p' vacuum) := by
  simp only [drive_zero]
  exact pulse_localized q ha β ρ

theorem odd_launch (i : Site) (q : Launch u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (p' : ℝ) :
    Localized (Motion.label β ρ γ 0) (fun h => drive i a ρ j h p' p (S i vacuum)) := by
  simp only [drive_one]
  exact shifted_localized i q ha β ρ

#print axioms S_ground
#print axioms ground_orthogonal
#print axioms drive_unit
#print axioms even_launch
#print axioms odd_launch
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
