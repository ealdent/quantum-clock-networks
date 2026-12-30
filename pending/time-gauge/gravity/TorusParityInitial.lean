import TorusParityQuadratic

/-! # The initial parity of the calibrated input tends to a fair coin -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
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

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {A : Family} {p : ℝ → ↥neutral} {C : ℝ}

theorem same_parity (k : Site) (x : ↥neutral) :
    chance k (launch k x) = chance k x := by
  have he : ⟪launch k x,parity k (launch k x)⟫_ℂ = ⟪x,parity k x⟫_ℂ := by
    rw [rotating,launch,conjugate_pair,symmetric k x x,
      (parity k).inner_map_map,sub_self]
    ring
  rw [chance_formula,he,launch_norm,chance_formula]

theorem fair (t : Test u a i j k d) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) :
    Tendsto (fun h => chance k (launch k (p h))) (𝓝[>] 0) (𝓝 (1/2)) := by
  have h0 : Tendsto (fun h => ⟪p h,parity k (p h)⟫_ℂ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (almost_orthogonal (ha.2 low) (ha.2 high)
      hp.localizes (reflected t.triad hp) (distinct_energies t))
  have he := (((Complex.continuous_re.tendsto _).comp h0).const_add 1).div_const 2
  rw [Complex.zero_re,add_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [same_parity,chance_formula,hp.localizes.unit _ hh,one_pow]
  rfl

#print axioms same_parity
#print axioms fair

end ADM.Quantum.TorusAtlas.Clip.WaveParity
