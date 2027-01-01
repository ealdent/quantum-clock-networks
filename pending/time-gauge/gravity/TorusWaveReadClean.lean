import TorusWaveReadOverlap

/-! # Orthogonalization preserves localization, particle cap, support and the absent vacuum -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def Clean (R : Finset AllMode) (h C : ℝ) (x : ↥neutral) :=
  Uses R h C x ∧ ⟪vacuum,x⟫_ℂ = 0

variable {R : Finset AllMode} {x y : ↥neutral} {h C : ℝ}

theorem Clean.linear (hx : Clean R h C x) (hy : Clean R h C y) (l r : ℂ) :
    Clean R h C (l • (x + r • y)) := by
  refine ⟨⟨Boundary.particles.smul_mem _
    (Boundary.particles.add_mem hx.1.1 (Boundary.particles.smul_mem _ hy.1.1)),?_⟩,?_⟩
  · intro μ hμ
    by_cases h1 : x.val μ = 0
    · apply hy.1.2
      intro h2
      apply hμ
      change l • (x.val μ + r • y.val μ) = 0
      rw [h1,h2,smul_zero,add_zero,smul_zero]
    exact hx.1.2 _ h1
  · rw [inner_smul_right,inner_add_right,inner_smul_right,hx.2,hy.2,mul_zero,add_zero,mul_zero]

theorem Clean.remove (hx : Clean R h C x) (hy : Clean R h C y) :
    Clean R h C (Capped.normalize (remove x y)) := by
  unfold Capped.normalize
  refine Eq.mp ?_ (hy.linear hx (‖WaveRead.remove x y‖:ℂ)⁻¹ (-⟪x,y⟫_ℂ))
  rw [neg_smul,← sub_eq_add_neg]
  rfl

def corrected (x y : ↥neutral) :=
  if 0 < ‖remove x y‖ then Capped.normalize (remove x y) else vacuum

theorem corrected_unit (x y : ↥neutral) : ‖corrected x y‖ = 1 := by
  unfold corrected
  split
  · exact Capped.normalize_unit ‹_›
  exact vacuum_unit

theorem corrected_zero (hx : ‖x‖ = 1) (ho : ⟪vacuum,x⟫_ℂ = 0) (y : ↥neutral) :
    ⟪x,corrected x y⟫_ℂ = 0 := by
  unfold corrected
  split
  · exact orthogonal hx _
  rw [← inner_conj_symm,ho,map_zero]

#print axioms Clean.linear
#print axioms Clean.remove
#print axioms corrected_unit
#print axioms corrected_zero

end ADM.Quantum.TorusAtlas.Clip.WaveRead
