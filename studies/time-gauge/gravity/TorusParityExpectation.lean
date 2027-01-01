import TorusParityInvisible

/-! # The exact operator gap recovered by a single outgoing parity flip -/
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

variable {A : Family} {p : ℝ → ↥neutral} {C L K : ℝ} {α : Labels}

abbrev Input (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (i j k : Site) (d C : ℝ) :=
  Arm (cornerLabel b ρ i j k d low) (circular i j k) C

theorem reflected (ht : Triad i j k) (hp : Input b ρ i j k d C p) :
    Localized (cornerLabel b ρ i j k d high) (fun h => parity k (p h)) := by
  rw [← flipped_label ht]
  exact flip_localized k hp.localizes

theorem mean_limit (hl : Center A s α L) (hp : Localized α p) :
    Tendsto (fun h => ⟪p h,(A h).H s (p h)⟫_ℂ) (𝓝[>] 0) (𝓝 (L:ℂ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ (central hl hp))
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hx : ⟪p h,(L:ℂ) • p h⟫_ℂ = (L:ℂ) := by
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hp.unit _ hh]
    simp
  nth_rw 1 [← hx]
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hp.unit _ hh,one_mul])

theorem difference (ht : Triad i j k) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) :
    Tendsto (fun h => offset k ((A h).H s) (p h)) (𝓝[>] 0) (𝓝 (splitEnergy u i j k d:ℂ)) := by
  rw [splitEnergy,Complex.ofReal_sub]
  exact (mean_limit (ha.2 high) (reflected ht hp)).sub (mean_limit (ha.2 low) hp.localizes)

#print axioms reflected
#print axioms mean_limit
#print axioms difference

end ADM.Quantum.TorusAtlas.Clip.WaveParity
