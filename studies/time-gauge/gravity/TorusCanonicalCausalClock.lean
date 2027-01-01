import TorusCanonicalCausalLimits
import TorusCanonicalProtocolBase

/-! # Coexistence with a growing clock on the same physical preparation -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Spectrum (ArrayClock Protocol displacement_pos)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {τ : ℝ} {p₀ : Profile τ} {b₀ : Slot}
  {L : ArrayClock p₀ b₀ s c a} {R : Protocol P L K} {N : ℝ → ℕ}

/-- The same cutoff N for both pulses. The displaced inputs include the
actual signal and the clock, in the same radiative Fock space. -/
def Together (R : Protocol P L K) (N : ℝ → ℕ) (p : Profile δ) (q : Profile σ)
    (b d : Slot) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0,
    Tests P.measurement p q b d (N h) (N h) h (R.steps h)
      (_root_.Metric.closedBall 0 (R.steps h:ℝ))
      (L.scan.write (Spectrum.displacement (R.size h)) '' K) (1 / Spectrum.displacement (R.steps h))

/-- Diagonalize only the clock protocol, preserving the given pulse schedule
and all its compact-family statements. -/
theorem clock (P : Apparatus ρ w D) (L : ArrayClock p₀ b₀ s c a)
    (hc : c ≠ 0) (hK : IsCompact K)
    (hp : P.measurement.Fires p b N) (hq : P.measurement.Fires q d N) :
    ∃ R : Protocol P L K, Together R N p q b d := by
  choose m hm k hk hh using L.resolve_overlay P hc hK
  have ht (n : ℕ) := uniform hp hq (n:ℝ) (isCompact_closedBall (0:X) (n:ℝ))
    (hK.image (L.scan.write (Spectrum.displacement (m n))).continuous) (one_div_pos.mpr (displacement_pos n))
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs (n : ℕ) : ∀ᶠ h : ℝ in 𝓝[>] 0, k n ≤ P.level h ∧
      (L.Steady P K h (k n) (m n) n ∧ L.Clear P K h (m n) n) ∧
      h * Spectrum.displacement (m n)^2 < 1/((n:ℝ)+1) ∧
      Tests P.measurement p q b d (N h) (N h) h n (_root_.Metric.closedBall 0 (n:ℝ))
        (L.scan.write (Spectrum.displacement (m n)) '' K) (1 / Spectrum.displacement n) :=
    (P.schedule.grows.eventually (eventually_ge_atTop (k n))).and ((hh n).and
      (((h0.mul_const (Spectrum.displacement (m n)^2)).eventually
        (gt_mem_nhds (by rw [zero_mul]; positivity))).and (ht n)))
  obtain ⟨n,hn,ho⟩ := Pair.Sequence.diagonal _ hs
  have hl : Tendsto (fun h => h * Spectrum.displacement (m (n h))^2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn) ?_
      (ho.mono fun _ hh => hh.2.2.1.le)
    filter_upwards [self_mem_nhdsWithin] with h hp'
    exact mul_nonneg (show 0 < h from hp').le (sq_nonneg _)
  exact ⟨⟨n,m ∘ n,k ∘ n,hn,ho.mono (fun _ h₁ => ⟨hm _,hk _,h₁.1⟩),
    ho.mono (fun _ h₁ => h₁.2.1.1),ho.mono (fun _ h₁ => h₁.2.1.2),hl⟩,
    ho.mono fun _ h₁ => h₁.2.2.2⟩

theorem together_exists (P : Apparatus ρ w D) (L : ArrayClock p₀ b₀ s c a)
    (p : Profile δ) (q : Profile σ) (b d : Slot) (hc : c ≠ 0) (hK : IsCompact K) :
    ∃ (N : ℝ → ℕ) (R : Protocol P L K), Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
      P.measurement.Fires p b N ∧ P.measurement.Fires q d N ∧ Together R N p q b d := by
  obtain ⟨N,hN,hp,hq⟩ := P.measurement.fire_pair p q b d hc
  obtain ⟨R,hR⟩ := clock P L hc hK hp hq
  exact ⟨N,R,hN,hp,hq,hR⟩

/-- Neither branch projects away the clock before or between pulses. -/
theorem Together.report (H : Together R N p q b d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ Q : Question a,
      Q.fits (R.steps h) (_root_.Metric.closedBall 0 (R.steps h:ℝ)) →
      Report (Q.first P.measurement (N h) p b h β) (Q.second P.measurement (N h) q d h β)
        (Q.predicted p q b d s c) (R.input h x) (1 / Spectrum.displacement (R.steps h)) := by
  unfold Together at H
  filter_upwards [H] with h hh β hm x hx Q hf
  exact hh β hm _ ⟨x,hx,rfl⟩ Q.r Q.t Q.y hf.1 Q.z hf.2.1 Q.l Q.j hf.2.2.1 hf.2.2.2

#print axioms clock
#print axioms together_exists
#print axioms Together.report

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
