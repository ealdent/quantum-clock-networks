import TorusWaveReadOutside

/-! # Two-state approximation in Hilbert norm with no projection during evolution -/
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

open TorusRead (balanced balanced_unit probability probability_stable)
variable {α β : Labels} {p q : ℝ → ↥neutral} {R : Finset AllMode} {C : ℝ}
  {A : Family} {L K κ ν ε : ℝ}

theorem Arms.normalized (h : Arms α β R C p q) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖detector p q z t‖ = 1 :=
  balanced_unit (h.left.unit _ ht) (h.right.unit _ ht) (h.orth _ ht) hz

def Rotates (A : Family) (κ s L K : ℝ) (p q : ℝ → ↥neutral) :=
  ∀ D ≥ 0, ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
    ‖propagator A κ s h v (plus p q h) -
      phasor κ L v • detector p q (phasor κ (K-L) v) h‖ ≤ ε

theorem Arms.rotation (h : Arms α β R C p q)
    (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K) (κ : ℝ) :
    Rotates A κ s L K p q := by
  intro D hD ε he
  filter_upwards [local_phase ha hl h.left κ D hD _ (half_pos he),
    local_phase ha hk h.right κ D hD _ (half_pos he)] with t h1 h2 v hv
  exact (approximate_balanced _ (h1 v hv) (h2 v hv)).trans_eq (by ring)

theorem Rotates.probabilities (hr : Rotates A κ s L K p q) (h : Arms α β R C p q)
    {D : ℝ} (hD : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D, ∀ w : ↥neutral, ‖w‖ = 1 →
      |scan A κ s (fun _ => w) (plus p q) t v -
        probability w (detector p q (phasor κ (K-L) v) t)| ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,hr _ hD _ (half_pos he)] with t ht hh v hv w hw
  have hx : ‖propagator A κ s t v (plus p q t)‖ = 1 := by
    rw [propagator,Path.U_norm]
    exact h.normalized ht norm_one
  have hy : ‖phasor κ L v • detector p q (phasor κ (K-L) v) t‖ = 1 := by
    rw [norm_smul,phasor_norm,one_mul]
    exact h.normalized ht (phasor_norm _ _ _)
  have hu := (probability_stable hw hx hy).trans (mul_le_mul_of_nonneg_left (hh _ hv) zero_le_two)
  unfold TorusRead.probability at hu
  rw [inner_smul_right,norm_mul,phasor_norm,one_mul] at hu
  exact hu.trans_eq (by ring)

#print axioms Arms.normalized
#print axioms Arms.rotation
#print axioms Rotates.probabilities

end ADM.Quantum.TorusAtlas.Clip.WaveRead
