import TorusWaveReadPacket

/-! # Two rank-one settings give the full sine and cosine of the relative phase -/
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

def survival (A : Family) (κ s : ℝ) (p q : ℝ → ↥neutral) :=
  scan A κ s (plus p q) (plus p q)

def sine (A : Family) (κ s : ℝ) (p q : ℝ → ↥neutral) :=
  scan A κ s (quad p q) (plus p q)

def channels (A : Family) (κ s : ℝ) (p q : ℝ → ↥neutral) (h v : ℝ) : Bool → ℝ
  | false => survival A κ s p q h v
  | true => sine A κ s p q h v

theorem Arms.channels_mem (h : Arms α β R C p q) (A : Family) (κ s : ℝ) {t : ℝ} (ht : 0 < t)
    (v : ℝ) (e : Bool) : channels A κ s p q t v e ∈ Icc 0 1 := by
  cases e
  · exact TorusRead.read_mem (A t) (κ/t) s (s+t*v) _ _
      (h.normalized ht norm_one) (h.normalized ht norm_one)
  · exact TorusRead.read_mem (A t) (κ/t) s (s+t*v) _ _
      (h.normalized ht Complex.norm_I) (h.normalized ht norm_one)

def Signal (A : Family) (κ s ν : ℝ) (p q : ℝ → ↥neutral) : Prop :=
  ∀ D ≥ 0, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
    ‖channels A κ s p q t v - reference ν v‖ ≤ ε

theorem Arms.signal (h : Arms α β R C p q)
    (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K) (κ : ℝ) :
    Signal A κ s (κ*(K-L)) p q := by
  intro D hD ε he
  have hu := h.rotation ha hl hk κ
  filter_upwards [self_mem_nhdsWithin,hu.probabilities h hD he,
    interference ha hl hk h.left h.right h.orth κ D hD ε he] with t ht hh h1 v hv
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  rintro (_|_) <;> rw [Pi.sub_apply,Real.norm_eq_abs]
  · exact h1 v hv
  have he' := hh v hv _ (h.normalized ht Complex.norm_I)
  have heq := quadrature_formula (h.left.unit _ ht) (h.right.unit _ ht) (h.orth t ht)
    norm_one κ (K-L) v
  rw [one_smul] at heq
  unfold detector at he'
  rw [heq] at he'
  exact he'

#print axioms Arms.channels_mem
#print axioms Arms.signal

end ADM.Quantum.TorusAtlas.Clip.WaveRead
