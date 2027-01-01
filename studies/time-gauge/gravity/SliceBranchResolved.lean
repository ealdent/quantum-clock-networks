import SliceBranchBornVariation
import SliceBranchRisk

/-! # From two localized inputs to a single coherent reading -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)

/-- All probabilities refer to a single use of the finite measurement.
The two disjoint events carry a correct joint reading. -/
structure Resolved (K : End) (n : ℕ) (x y z : Sample.Hilbert) (a b : ℂ)
    (S T : Finset (Fin (n+1))) (δ : ℝ) : Prop where
  unit : ‖z‖ = 1
  disjoint : Disjoint S T
  left : |Sample.ev z (Sample.event K n S) - ‖a‖^2| < δ
  right : |Sample.ev z (Sample.event K n T) - ‖b‖^2| < δ
  miss : Sample.ev z (Sample.event K n (S ∪ T)ᶜ) < δ
  law : ∑ k, |Sample.prob K n z k -
      (‖a‖^2 * Sample.prob K n x k + ‖b‖^2 * Sample.prob K n y k)| < δ

/-- Both component errors can be made small enough with one threshold
that is independent of the amplitudes and of the number of bins. -/
def Budget (ε δ : ℝ) := 0 < ε ∧ ε ≤ 1/16 ∧
    ε + Real.sqrt ε < δ ∧ 4*ε < δ ∧ 4*Real.sqrt ε < δ

theorem budget_exists {δ : ℝ} (hd : 0 < δ) : ∃ ε, Budget ε δ := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact (show ∀ᶠ ε in 𝓝[>] (0:ℝ), Budget ε δ by
    filter_upwards [self_mem_nhdsWithin,hi.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
      (hi.add hs).eventually (gt_mem_nhds (show 0+0<δ by simpa)),
      (hi.const_mul 4).eventually (gt_mem_nhds (show 4*0<δ by simpa)),
      (hs.const_mul 4).eventually (gt_mem_nhds (show 4*0<δ by simpa))]
        with ε he hu ha hb hc
    exact ⟨he,le_of_lt hu,ha,hb,hc⟩).exists

theorem resolve {K : End} {n : ℕ} {x y : Sample.Hilbert} {a b : ℂ}
    {S T : Finset (Fin (n+1))} {ε δ : ℝ}
    (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hw : ‖a‖^2 + ‖b‖^2 = 1) (hd : Budget ε δ) (hst : Disjoint S T)
    (hs : 1-ε ≤ Sample.ev x (Sample.event K n S))
    (ht : 1-ε ≤ Sample.ev y (Sample.event K n T))
    (hs' : Sample.ev y (Sample.event K n S) ≤ ε)
    (ht' : Sample.ev x (Sample.event K n T) ≤ ε)
    (hu : Sample.ev x (Sample.event K n (S ∪ T)ᶜ) ≤ ε)
    (hv : Sample.ev y (Sample.event K n (S ∪ T)ᶜ) ≤ ε) :
    Resolved K n x y (normalized (a • x + b • y)) a b S T δ := by
  obtain ⟨_,hε,h₁,h₂,h₃⟩ := hd
  obtain ⟨h₀,_,hl⟩ := sample_tight ha hc S hx hy hw hs hs'
  have hr := (sample_tight ha hc T hy hx (show ‖b‖^2 + ‖a‖^2 = 1 by rw [add_comm,hw]) ht ht').2.2
  rw [add_comm (b • y)] at hr
  obtain ⟨hz,hz'⟩ := normalized_ready h₀ hε
  exact ⟨hz',hst,hl.trans_lt h₁,hr.trans_lt h₁,
    (sample_both_normalized ha hc _ hw hu hv hz).trans_lt h₂,
    (sample_variation ha hc S hx hy hw hs hs').trans_lt h₃⟩
#print axioms budget_exists
#print axioms resolve

end Branch

end ADM.Slice
