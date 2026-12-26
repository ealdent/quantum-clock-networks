import Formal.ClockWitnessContinuity

/-!
The same three banks attain the maximum over arbitrary
finite stationary memories. The threshold b concerns the
unconditional probability that the first two banks agree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Filter Topology
variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
def Best (P : Pair G δ) (d : ℕ) [NeZero d] (b g : ℝ) : Prop :=
  (∃ u, weight u = 1 ∧ Eigen (freeThree G d) (Register.total d δ + level δ (center d)) u ∧
    b ≤ success (left P d) (right P d) u ∧ three (left P d) (right P d) (third P d) u = g) ∧
  ∀ {I Y : Type} [Fintype I] [Fintype Y] (H : Operator Y), SymmetricOp H →
    ∀ (Q : Meter d Y) (u : I → (Bank d X × Bank d X) × Y → ℂ) (r : I → ℝ),
      (∀ i, Eigen (joined (independentOp (copies G (Slots d))) H) (r i) (u i)) →
      ∑ i, weight (u i) = 1 →
      b ≤ ∑ i, success (left P d) (right P d) (u i) →
      ∑ i, three (left P d) (right P d) Q (u i) ≤ g

variable (s : SymmetricOp G) (p : δ ≠ 0)
include s p

theorem frontier {a : ℝ} (h : 0 ≤ a) : Best P d (accuracy d a) (optimum d a) := by
  constructor
  · obtain ⟨u,n,k,t,r⟩ := three_banks P d h
    exact ⟨u,n,k,t.ge,r⟩
  intro I Y _ _ H k Q u r e n z
  rw [optimal_score h]
  exact conditional (bank_ladder P d) (pair_sym _ (copies_sym _ s))
    k p u r e n Q z h

theorem plateau {b : ℝ} (h : b ≤ accuracy d 0) : Best P d b (factor d 0) := by
  constructor
  · obtain ⟨u,n,k,t,r⟩ := three_banks P d (le_refl (0:ℝ))
    rw [optimal_score (le_refl (0:ℝ)),zero_mul,add_zero,mul_one] at r
    exact ⟨u,n,k,h.trans_eq t.symm,r⟩
  intro I Y _ _ H k Q u r e n _
  have j := mixed_three (bank_ladder P d) (pair_sym _ (copies_sym _ s))
    k p u r e n Q (le_refl (0:ℝ))
  simpa only [zero_mul,add_zero,mul_one] using j

theorem exact_end : Best P d 1 (1/d) := by
  constructor
  · refine ⟨array (left P d) (right P d) (right P d) peak,?_,
      array_energy _ (bank_ladder P d) (fun z => right_energy z P),?_,?_⟩
    · rw [array_weight,resource,sum_eq_single 0]
      · simp [peak,full_capacity]
      · exact fun i _ h => by simp [peak,h]
      simp
    · rw [array_agreement,sum_eq_single 0]
      · simp [peak]
      · exact fun i _ h => by simp [peak,h]
      simp
    rw [third,array_score]
    simp [peak]
  intro I Y _ _ H k Q u r e n z
  apply ge_of_tendsto (factor_limit (d:=d))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  simpa only [sub_self,mul_zero,add_zero,mul_one] using conditional (bank_ladder P d)
    (pair_sym _ (copies_sym _ s)) k p u r e n Q z ha

theorem best_exists (b : ℝ) (h : b ≤ 1) : ∃ g, Best P d b g := by
  rcases h.eq_or_lt with rfl | g
  · exact ⟨_,exact_end P s p⟩
  rcases le_total b (accuracy d 0) with k | k
  · exact ⟨_,plateau P s p k⟩
  obtain ⟨a,t,rfl⟩ := range_of_accuracy k g
  exact ⟨_,frontier P s p t⟩

end ClockNetwork.Witness
