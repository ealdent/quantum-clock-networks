import GowdyVolumeSharpProfile

/-! # Quadratic initial energy gives control of both geometric readings throughout evolution -/
noncomputable section
namespace ADM.Gowdy.VolumeSharp
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumePack VolumeTravel VolumeGraph
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : E} {x z : Kin E} {s h t D H : ℝ}

variable {N : ℕ} [NeZero N] (A : Lattice N E)

theorem profile (hD : 0 ≤ D) (hs : 0 < s)
    (v : fixed A) (hn : ‖v‖ = 1) (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    Profile D (law (physical A) (X v s)) := by
  obtain ⟨z,hz,hb⟩ := divide v hs
  have hx := X_unit hn s
  have h₀ (c : ℝ) : law (physical A) (X v s) (0,c) = seed c := by
    rw [law,below,slice_zero,seed,left_eq hn]
  refine ⟨?_,h₀,fun hab hd => slice_cone (physical A) hab hd _,?_,?_⟩
  · intro p
    exact ⟨below_nonneg _ _ _ _,(below_le (physical A) (X v s) p.1 p.2).trans_eq
      (by rw [hx,one_pow])⟩
  · intro p q
    let h := |p.1| + |q.1|
    have hh : 0 ≤ h := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hp : p.1 ∈ Icc (-h) h := abs_le.mp (le_add_of_nonneg_right (abs_nonneg _))
    have hq : q.1 ∈ Icc (-h) h := abs_le.mp (le_add_of_nonneg_left (abs_nonneg _))
    have hc := VolumeRegular.joint_bound (physical A) p.2 q.2 hp hq (X_support v s) hz
      (fun _ ht => packet_bound A hh ht.2 hD hs v hn hi hz)
    rw [hx,one_pow,mul_one,mul_one] at hc
    exact hc
  · intro h w hh hw L
    have ht := VolumeTravel.propagation (physical A) (L := L) hh hw hz (X_band v s) hb
      (fun _ ht => packet_bound A hh ht.2 hD hs v hn hi hz)
    have h₁ := below_add (physical A) (X v s) h (L+w)
    have h₂ := below_add (physical A) (X v s) 0 L
    rw [hx,one_pow] at h₁ h₂ ht
    rw [below,slice_zero,left_eq hn] at h₂
    rw [left_eq hn] at ht
    unfold law seed
    linarith only [h₁,h₂,ht]

#print axioms profile

end ADM.Gowdy.VolumeSharp
