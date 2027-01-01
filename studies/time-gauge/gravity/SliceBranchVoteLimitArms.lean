import SliceBranchVoteLimitBase
import SliceBranchRealize
import SliceBranchVote

/-! # From joint clock scores to the sign marginal on two branches -/
noncomputable section
namespace ADM.Slice.Branch.Vote
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D r t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

theorem accurate_yes {n : ℕ} :
    accurate q₁ q₂ true t η n ⊆ nonnegative n := by
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(first_iff _).mp
    ((accurate_iff q₁ q₂).mp hk).1⟩

theorem accurate_no {n : ℕ} :
    accurate q₁ q₂ false t η n ⊆ (nonnegative n)ᶜ := by
  intro k hk
  exact Finset.mem_compl.mpr fun h => ((second_iff _).mp
    ((accurate_iff q₁ q₂).mp hk).1).not_ge (Finset.mem_filter.mp h).2

/-- Use only the two pure cases of the joint score. The sign vote itself
does not depend on the trajectories, the tolerances, or either preparation. -/
theorem arms {K : AntiWick.Infinite.End} {n : ℕ} {x y : Sample.Hilbert}
    (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : 0 < δ)
    (hj : ∀ z v : ℂ, ‖z‖^2 + ‖v‖^2 = 1 →
      Resolved K n x y (normalized (z • x + v • y)) z v
        (accurate q₁ q₂ true r η n) (accurate q₁ q₂ false t η n) (δ^2)) :
    ‖effect K n x - x‖ < δ ∧ ‖effect K n y‖ < δ ∧ ∀ v, ‖effect K n v‖ ≤ ‖v‖ := by
  have hl := (hj 1 0 (by norm_num)).left
  have hr := (hj 0 1 (by norm_num)).right
  simp only [one_smul,zero_smul,add_zero,normalized,hx,Complex.ofReal_one,inv_one,
    norm_one,one_pow] at hl
  simp only [one_smul,zero_smul,zero_add,normalized,hy,Complex.ofReal_one,inv_one,
    norm_one,one_pow] at hr
  apply action (selfadjoint hk n) (fun v => (sampleDetector hk hc n).event_bounds
    (nonnegative n) v) hx hd
  · refine lt_of_lt_of_le ?_ ((sampleDetector hk hc n).event_mono
      (accurate_yes (q₁:=q₁) (q₂:=q₂) (t:=r) (η:=η)) x)
    change 1 - δ^2 < Sample.ev x (Sample.event K n (accurate q₁ q₂ true r η n))
    linarith only [(abs_lt.mp hl).1]
  · have hm : Sample.ev y (Sample.event K n (accurate q₁ q₂ false t η n)) ≤
        Sample.ev y (Sample.event K n (nonnegative n)ᶜ) :=
      (sampleDetector hk hc n).event_mono accurate_no y
    rw [event_complement _ _ hy] at hm
    change Sample.ev y (Sample.event K n (nonnegative n)) < δ^2
    linarith only [hm,(abs_lt.mp hr).1]

#print axioms arms
end ADM.Slice.Branch.Vote
