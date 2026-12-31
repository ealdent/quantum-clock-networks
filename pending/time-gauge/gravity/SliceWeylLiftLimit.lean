import SliceWeylLiftFlow

/-! # Strong convergence on compact time intervals without a momentum cutoff -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 250000

open Quantum.AntiWick.Infinite (neutral)

namespace Reserve
variable {E : ℕ → Occ → Occ} (h : Reserve E)

include h in
theorem uniform_eval {Y G : Type} [TopologicalSpace Y] [UniformSpace G]
    {K : Set Y} (hK : IsCompact K) (f : (Occ → ℝ) → Y → G)
    (hf : Continuous (fun p : (Occ → ℝ) × Y => f p.1 p.2)) :
    TendstoUniformlyOn (fun R => f (relative E R)) (f total) atTop K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let u : C((Occ → ℝ) × K,G) := ⟨fun p => f p.1 p.2.val,
    hf.comp' (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hu : Tendsto (fun R => u.curry (relative E R)) atTop (𝓝 (u.curry total)) :=
    (u.curry.continuous.tendsto _).comp h.relative_limit
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hu

include h in
theorem uniform_compact {K : Set (ℝ × Space)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun R p => dynamics E R p.1 p.2) (fun p => flow p.1 p.2) atTop K := by
  have hi : Continuous (fun p : (Occ → ℝ) × ℝ × Space => ((p.1,p.2.1),p.2.2)) :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hj := move_joint.comp' hi
  have hc := h.uniform_eval hK (fun ω (p : ℝ × Space) => move ω p.1 p.2) hj
  simp only [move_total] at hc
  exact hc

include h in
theorem uniform (x : Space) (T : ℝ) :
    TendstoUniformlyOn (fun R t => dynamics E R t x) (fun t => flow t x)
      atTop (Icc (-T) T) := by
  have hi : Continuous (fun p : (Occ → ℝ) × ℝ => (p,x)) := continuous_id.prodMk continuous_const
  have hj := move_joint.comp' hi
  have hc := h.uniform_eval (isCompact_Icc (a:=-T) (b:=T)) (fun ω t => move ω t x) hj
  simp only [move_total] at hc
  exact hc

include h in
theorem uniform_norm (x : Space) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ T → ‖dynamics E R t x - flow t x‖ < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform x T) ε he] with R hr t ht
  have h' := hr t (abs_le.mp ht)
  rwa [dist_comm,dist_eq_norm] at h'

/-- The target vectors are re-encoded at the same carrier level on both sides. -/
theorem uniform_encoded (x : Space) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖phase (6*(R:ℝ)*t) • flow t (h.seat R x) - h.seat R (flow t x)‖ < ε := by
  filter_upwards [h.uniform_norm x T he] with R hr t ht
  rw [← h.intertwine,← map_sub,LinearIsometry.norm_map]
  exact hr t ht

theorem uniform_physical (x : Space) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖phase (6*(R:ℝ)*t) • toAmbient (flow t (h.seat R x)) -
        (h.physical R (flow t x)).val‖ < ε := by
  filter_upwards [h.uniform_encoded x T he] with R hr t ht
  rw [h.physical_val,← map_smul,← map_sub,LinearIsometry.norm_map]
  exact hr t ht

#print axioms uniform_eval
#print axioms uniform_compact
#print axioms uniform
#print axioms uniform_encoded
#print axioms uniform_physical
end Reserve
end ADM.Slice.Tidal.Fock.Lift
