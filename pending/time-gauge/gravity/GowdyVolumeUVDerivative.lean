import GowdyVolumeUVDerivativeWord

/-! # The regular vacuum has a strong derivative linear in scale momentum -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

open Product (Word reference slot)
variable {k a A : ℝ}

def creation (k A : ℝ) (n : ℕ) : Radiation :=
  slot (reference ground) n ((-Complex.I * (shearRate (omega k n) A:ℂ)/4) • ket 1)

theorem smooth_vacuum (hk : k ≠ 0) (A : ℝ) :
    ∃ y : Radiation, Tendsto (fun N => ∑ n ∈ Finset.range N, creation k A n) atTop (𝓝 y) ∧
      HasDerivAt (fun b => smoothTower k A b Ω) y A :=
  smooth_word hk A (reference ground) _ (site_vacuum_deriv hk A)

def tangent (A : ℝ) : Radiation := deriv (fun b => smoothTower 1 A b Ω) A

theorem tangent_limit (A : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, creation 1 A n) atTop (𝓝 (tangent A)) := by
  obtain ⟨y,hy,hd⟩ := smooth_vacuum one_ne_zero A
  rwa [tangent,hd.deriv]

theorem creation_scale (k A : ℝ) (n : ℕ) :
    creation k A n = (k:ℂ) • creation 1 A n := by
  rw [creation,creation,← map_smul,smul_smul,shearRate_omega,shearRate_omega,one_mul,
    Complex.ofReal_mul]
  congr 2
  ring

theorem smooth_vacuum_deriv (hk : k ≠ 0) (A : ℝ) :
    HasDerivAt (fun b => smoothTower k A b Ω) ((k:ℂ) • tangent A) A := by
  obtain ⟨y,hy,hd⟩ := smooth_vacuum hk A
  have hs := (tangent_limit A).const_smul (k:ℂ)
  apply hd.congr_deriv
  exact tendsto_nhds_unique hy (hs.congr fun N => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => (creation_scale ..).symm)

#print axioms creation
#print axioms smooth_vacuum
#print axioms tangent
#print axioms tangent_limit
#print axioms creation_scale
#print axioms smooth_vacuum_deriv

end ADM.Gowdy.VolumeUV
