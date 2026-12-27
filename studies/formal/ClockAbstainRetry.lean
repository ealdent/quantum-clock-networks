import Formal.ClockAbstainSharp

/-!
Compute the actual probability of the third outcome.
Under independent retries the unresolved fraction tends
to zero, the first-report law sums to one and the tail
sum gives the expected number of pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

open Filter Topology
variable {d : Z → ℂ}

theorem unresolved (h : State ρ) (a : ExchangeRead.Stationary H ρ) (p : UnitPhases d)
    (F : Z → ℝ) (t s : ℝ) (f : Bool) :
    BinaryStates.probability (record (test H F ρ s) none) (twins F (rotate d ρ) t s f) =
      1 - rate F ρ s := by
  have k := prepared (rotate_state h p) F t s f
  have m : ∀ A B : Operator (Z × Z),
      BinaryStates.probability (A+B) (twins F (rotate d ρ) t s f) =
      BinaryStates.probability A (twins F (rotate d ρ) t s f) +
      BinaryStates.probability B (twins F (rotate d ρ) t s f) := by
    intro A B
    simp only [BinaryStates.probability,map_add,add_mul,Matrix.trace_add,Complex.add_re]
  have b := (outcomes h a p F t s f).1
  have e := (outcomes h a p F t s (!f)).2
  rw [Bool.not_not] at e
  rw [record,Epoch.other k,m]
  unfold answer at b e
  cases f <;> simp_all only [Bool.not_false,Bool.not_true,add_zero,zero_add]

theorem retry (h : State ρ) (g : 0 < rate F ρ s) {q : ℕ → ℝ}
    (start : q 0 = 1) (independent : ∀ n, q (n+1) = q n * (1-rate F ρ s)) :
    (∀ n, q n = (1-rate F ρ s)^n) ∧
    Tendsto q atTop (𝓝 0) ∧ HasSum (fun n => q n * rate F ρ s) 1 ∧
    HasSum q (rate F ρ s)⁻¹ ∧ 2 ≤ (rate F ρ s)⁻¹ := by
  have e : ∀ n, q n = (1-rate F ρ s)^n := by
    intro n
    induction n with
    | zero => rw [start,pow_zero]
    | succ n ih => rw [independent,ih,pow_succ]
  have b := half h F s
  have u : 0 ≤ 1-rate F ρ s := by linarith
  have v : 1-rate F ρ s < 1 := by linarith
  have r : HasSum q (rate F ρ s)⁻¹ := by
    rw [funext e]
    simpa only [sub_sub_cancel] using hasSum_geometric_of_lt_one u v
  have m := r.mul_right (rate F ρ s)
  rw [inv_mul_cancel₀ g.ne'] at m
  refine ⟨e,?_,m,r,?_⟩
  · rw [funext e]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one u v
  rw [← one_div,le_div_iff₀ g];linarith

end ClockNetwork.Abstain
