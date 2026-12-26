import Formal.ClockChallengeRandom

/-!
Averaging the answer probabilities before checking calibration
permits cancellation of signed errors between branches. A sharp
projector has no cancellation on either of its certain answers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

open Witness
namespace Plan
variable (A : Plan H I) (u : X → ℂ)
def answer (i : I) :=
  letI := A.finite i
  (A.reader i).yes u
def yes := ∑ i, A.chance i * A.answer u i
def accurate (P : Operator X) (ε : ℝ) := ∀ u, |A.yes u - mean P u| ≤ ε * weight u
def part (P : Operator X) (i : I) :=
  letI := A.finite i
  (A.reader i).loss P u

theorem combine (P : Operator X) :
    ∑ i, A.chance i * A.part u P i =
    (weight (P u) - A.yes (P u) + A.yes (u-P u))/weight u := by
  have a (i : I) : A.part u P i =
      (weight (P u) - A.answer (P u) i + A.answer (u-P u) i) / weight u := rfl
  simp only [a,mul_div_assoc',← sum_div,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,← sum_mul,A.total,one_mul,yes]

theorem mistake (b : Sharp P) (p : 0 < weight u) {ε : ℝ} (e : A.accurate P ε) :
    ∑ i, A.chance i * A.part u P i ≤ ε := by
  rw [combine,div_le_iff₀ p]
  have l := (abs_le.mp (e (P u))).1
  have t := (abs_le.mp (e (u-P u))).2
  rw [b.probability,b.twice] at l
  rw [b.complement,sub_zero] at t
  linarith only [l,t,congrArg (fun x => ε*x) (b.split u)]
end Plan

end ClockNetwork.Challenge
