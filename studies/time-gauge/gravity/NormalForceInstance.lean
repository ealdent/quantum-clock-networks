import NormalForceGravity
import ConformalNormalStrict
import HJOperator

/-! # All differential and traced force identities on the actual ordinary Hamiltonian -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Erase
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

def wavePositions : Positions Wave where
  acts x A := A = HJ.M x
  single e f := e.trans f.symm
  unit := (M_label 1).trans wave_labels.unit |>.symm
  add := by
    intro x y A B e f
    rw [e,f,map_add]
  scale := by
    intro x A c e
    rw [e,map_smul]
    rw [show (c:ℂ) = c • (1:ℂ) by rw [Complex.real_smul,mul_one],smul_one_smul]
  commute := by
    intro x y A B e f
    rw [e,f,move,M_comm]
    exact (congrArg (fun t : Op Wave => Complex.I • t) (sub_self (HJ.M y * HJ.M x))).trans
      (smul_zero _)

theorem wave_position (p : L) : wavePositions.acts (ofLabel p) (mult p) :=
  (M_label p).symm

theorem wave_differentiates (u : Interaction) (r : ℝ) (p : L) (x : Integrated) :
    wavePositions.differentiates (H u r 1) (mult p) p x := by
  intro B h
  obtain ⟨b,rfl⟩ := ofLabel_surjective x
  rw [wavePositions.single h (wave_position b),push_label]
  have e := wave_principal u r p b
  unfold Principal at e
  rw [e,smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul]
  exact wave_position _

theorem wave_force_data (u : Interaction) (r : ℝ) :
    ForceData wavePositions (H u r 1) mult (Conformal.remainder u r) := by
  refine ⟨Conformal.noGrad_remainder _ _,fun p _ => wave_position p,?_,
    fun p _ _ x _ _ => wave_differentiates u r p x⟩
  rw [traceCombination,Conformal.normal_force]
  exact wave_position _

theorem wave_volume_readout (u : Interaction) (r : ℝ) :
    VolumeReadout wavePositions (H u r 1) (fun f => mult (smearedHalf f)) :=
  ⟨fun _ => wave_position _,fun _ _ => wave_differentiates _ _ _ _,
    fun _ => wave_differentiates _ _ _ _⟩

theorem wave_curvature_trivial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {j : Wave →ₗ[ℂ] E} (u : Interaction) (r : ℝ)
    (k : Sym j (H u r 1)) (m : ∀ p, Probe p → Sym j (mult p))
    (q : ∀ f, Sym j (mult (smearedHalf f)))
    (order : ∀ x n, ‖j (mult (smearedHalf (mode n)) x)‖ ≤ ‖j (mult halfDensity x)‖) :
    j = 0 :=
  (wave_force_data u r).trivial (wave_volume_readout u r) k m q
    (fun x n => by rw [smearedHalf_one]; exact order x n)
#print axioms wave_position
#print axioms wave_differentiates
#print axioms wave_force_data
#print axioms wave_volume_readout
#print axioms wave_curvature_trivial
end ADM.Quantum.NormalField
