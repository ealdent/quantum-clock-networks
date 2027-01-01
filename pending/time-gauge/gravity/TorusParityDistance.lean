import TorusParityExpectation

/-! # Operator norm separation from every sum of terms preserving at least one parity -/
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

variable {A : Family} {p : ℝ → ↥neutral} {C r : ℝ}

theorem expect_bound {x : ↥neutral} (hx : ‖x‖ = 1) (B : Operator) :
    ‖⟪x,B x⟫_ℂ‖ ≤ ‖B‖ :=
  (norm_inner_le_norm _ _).trans (by rw [hx,one_mul]; simpa [hx] using B.le_opNorm x)

theorem offset_bound (k : Site) {x : ↥neutral} (hx : ‖x‖ = 1) (B : Operator) :
    ‖offset k B x‖ ≤ 2*‖B‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (expect_bound (((parity k).norm_map _).trans hx) B) (expect_bound hx B))

theorem distance (ht : Triad i j k) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) (hr : r < |splitEnergy u i j k d|/2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ B ∈ Alternatives i j k, r < ‖(A h).H s - B‖ := by
  have hn := (difference ht hp ha).norm
  rw [Complex.norm_real,Real.norm_eq_abs] at hn
  filter_upwards [self_mem_nhdsWithin,hp.finite,hn.eventually (lt_mem_nhds
    (show 2*r < |splitEnergy u i j k d| by linarith))] with h hh hf hd B hB
  have hx : OnTriangle i j k (p h) := fun μ hμ => (hf.1.2 μ hμ).2
  have he : offset k ((A h).H s - B) (p h) = offset k ((A h).H s) (p h) := by
    have hz := offset_zero ht hx hB
    rw [offset] at hz
    rw [offset,offset,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      inner_sub_right,inner_sub_right,sub_eq_zero.mp hz]
    ring
  have he' := offset_bound k (hp.localizes.unit _ hh) ((A h).H s - B)
  rw [he] at he'
  exact lt_of_mul_lt_mul_left (hd.trans_le he') (by norm_num)

#print axioms expect_bound
#print axioms offset_bound
#print axioms distance

end ADM.Quantum.TorusAtlas.Clip.WaveParity
