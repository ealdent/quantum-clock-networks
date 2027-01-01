import TorusPacketTail
import TorusPacketLogMass

/-! # Exact finite-center preparation in the infinite neutral Hilbert space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}

variable {z : Mode S → ℂ} {q : ℕ} {μ : Occ S} {U : Set Labels} {η δ : ℝ}

theorem projection_bound (hq : 0 < q) (hμ : TorusQuantum.momentum μ = 0)
    (hm : ∀ i, ‖z i‖^2 = (μ.count i : ℝ) / q) {h : ℝ} (hh : 0 < h)
    (hδ : 0 < δ) (hu : ∀ y : Labels, ‖z - y ∘ embed S‖ < δ → y ∈ U) :
    Controls U h (price μ * (Ray.penalty S (rounds q h) *
      tail (S:=S) 0 (δ * Real.sqrt (rounds q h:ℝ)))) (state z h) := by
  intro f hf hb hi hp he
  have hk := mul_nonneg (price_pos μ).le (Ray.penalty_nonneg S (rounds q h))
  refine le_trans (Ray.prepared_le f hf hb hi hp (source z h) hk (mass hq hμ hm hh)) ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [tail_translate _ (center z h),tail,← Ray.insert_diagonal _ (far_measurable _ _)
    (far_bound _ _)]
  exact operator_mono _ _ _ _ _ (dominates hδ hu hh hq hb he) (source z h)

theorem Controls.mono {h η' : ℝ} {ψ : ↥neutral} {V : Set Labels}
    (hc : Controls U h η ψ) (hu : U ⊆ V) (hη : η ≤ η') : Controls V h η' ψ :=
  fun f hf hb hi hp he => (hc f hf hb hi hp (fun y hy => he y (hu hy))).trans hη

theorem finite (hz : Admissible z) (hu : Fits z U) (hη : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Controls U h η (state z h) := by
  obtain ⟨q,hq,μ,hμ,hm⟩ := hz
  obtain ⟨δ,hδ,he⟩ := hu
  have ht := ((tail_decay S hδ).comp (rounds_tend hq)).const_mul (price μ)
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hη)] with h hh he'
  exact (projection_bound hq hμ hm (show 0 < h from hh) hδ he).mono Subset.rfl (le_of_lt he')

/-- Finitely many modes are excited before the exact projection. No spatial
cutoff is placed on the Hilbert space or the observable. -/
def Prepared (h : ℝ) (ψ : ↥neutral) : Prop :=
  ∃ (S : Finset Site) (z : Mode S → ℂ), Admissible z ∧ ψ = state z h

theorem Prepared.unit {h : ℝ} {ψ : ↥neutral} (hp : Prepared h ψ) (hh : 0 < h) :
    ‖ψ‖ = 1 := by
  obtain ⟨S,z,hz,rfl⟩ := hp
  exact state_unit hz hh

/-- Product-topology concentration for invariant tests. The family is fixed
before choosing the neighborhood and its confidence threshold. -/
structure Initialized (α : Labels) (ψ : ℝ → ↥neutral) : Prop where
  prepared : ∀ h > 0, Prepared h (ψ h)
  control : ∀ U ∈ 𝓝 α, ∀ η > 0, ∀ᶠ h in 𝓝[>] 0, Controls U h η (ψ h)

#print axioms projection_bound
#print axioms finite
#print axioms Prepared.unit

end ADM.Quantum.AntiWick.Infinite.Packet
