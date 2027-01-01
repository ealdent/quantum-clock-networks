import OscillatorADMFinite

/-! # Strong generator tests on the intrinsic core and sequence witnesses -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace WaveGraph
variable {m c : ℝ} {σ : R} {F : R → P} {Ψ : R → Space}

open HalfFock.Oscillator.Profile (state)
open HalfFock.Oscillator.Approx.Smoothing (CompactSet trial allowed compact_graph compact_image)
variable {S T : Set R}


theorem derivative_slice (hm : 0 < m) (hs : Positive σ) {w : tests m}
    (h : Cylinder m w.val F) (r : R) :
    derivative (sectionOf w) σ r = derivative F σ r := by
  have a := ((joint w).represents.equivalence hm h.represents).mp rfl
  have b : (fun t : ℝ => embed (sectionOf w (σ+t • r))) =ᶠ[𝓝 0]
      fun t => embed (F (σ+t • r)) := by
    filter_upwards [(Variation.line σ r).positive
      (by simpa using hs)] with t ht
    exact a _ ht
  exact b.deriv_eq

/-- Values, full normal action, clock derivatives and matter generator
actions in norm, on actual ADM waves. The profile representative used for
the derivatives and generator can be exchanged for any other cylinder. -/
theorem compact_normal_graph (hm : 0 < m) (hc : rateH c ≠ 0) (σ₀ : R) (p : P)
    (h : CompactSet S) (k : CompactSet T) (hp : ∀ σ ∈ S, Positive σ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ σ, ∀ a : σ ∈ S, ∀ r ∈ T,
      let w := approximating m c σ₀ p n
      Fits hm c (fun s => state m (rateH c) σ₀ s (embed p)) w (hp σ a) r ε ∧
      HalfFock.Oscillator.Approx.Error m (rateH c) σ₀ p (sectionOf w) σ r ε := by
  filter_upwards [compact_core hm hc σ₀ p h k hp ε he,
    compact_graph m hc σ₀ p h k hp ε he] with n v g σ a r b
  refine ⟨v _ a _ b,?_⟩
  let w := approximating m c σ₀ p n
  have z : Cylinder m w.val (trial m (rateH c) σ₀ p n) :=
    lift_spec m (allowed m (rateH c) σ₀ p n)
  have eq : sectionOf w σ = trial m (rateH c) σ₀ p n σ :=
    HalfFock.embed_injective (((joint w).represents.equivalence hm z.represents).mp rfl σ (hp _ a))
  have d := derivative_slice hm (hp _ a) z r
  have e := g σ a r b
  change HalfFock.Oscillator.Approx.Error m (rateH c) σ₀ p (sectionOf w) σ r ε
  constructor
  · rw [eq]; exact e.value
  · rw [d]; exact e.first
  · rw [eq]; exact e.action
  · rw [HalfFock.Oscillator.Approx.residual,eq,d]; exact e.equation

/-- Each completed solution has a sequence on each fixed pair of compact
families. Unlike the core result, the sequence may depend on the families. -/
theorem compact_sequence (hm : 0 < m) (u : Solution m (rateH c) Ψ)
    (h : CompactSet S) (k : CompactSet T) (hp : ∀ σ ∈ S, Positive σ) :
    ∃ v : ℕ → tests m, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ σ, ∀ a : σ ∈ S, ∀ r ∈ T,
      Fits hm c Ψ (v n) (hp σ a) r ε := by
  choose v hv using (fun n : ℕ => compact_of_solution hm u S T h k hp
    (1/((n:ℝ)+1)) (by positivity))
  refine ⟨v,fun ε he => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds he)] with n hn σ a r b
  exact ⟨(hv n _ a _ b).1.trans hn,(hv n _ a _ b).2.trans hn⟩

#print axioms derivative_slice
#print axioms compact_normal_graph
#print axioms compact_sequence
end WaveGraph
end ADM.Quantum.Response
