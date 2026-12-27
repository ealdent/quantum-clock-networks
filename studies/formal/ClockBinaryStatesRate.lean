import Formal.ClockBinaryStatesPriorsChange

/-!
A single pair of states works for every accuracy and every
positive choice of priors. A single calibrated reader at each
accuracy simultaneously attains the upper bound for all priors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

def penalty (w : Bool → ℝ) := (Real.sqrt (rare w))^n * charge L

theorem penalty_pos {w : Bool → ℝ} (u : Law w) : 0 < penalty L w :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (rare_pos u)) _) (charge_pos L)

theorem necessary (s : SymmetricOp H) (q : Sharp P) (p : 0 < n)
    (g : Storage.independent L) (A : Plan H I) {w : Bool → ℝ} (u : Law w) :
    penalty L w ≤ A.capacity * (Real.sqrt (loss L A w))^n := by
  have t := Real.sqrt_le_sqrt (compare L A (original L s q p g) u)
  rw [Real.sqrt_mul (rare_pos u).le] at t
  apply (mul_le_mul_of_nonneg_left (expected L A s q g p)
    (pow_nonneg (Real.sqrt_nonneg (rare w)) n)).trans
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) t _) A.cap_nn

theorem positive (s : SymmetricOp H) (q : Sharp P) (p : 0 < n) (g : Storage.independent L)
    (A : Plan H I) {w : Bool → ℝ} (u : Law w) : 0 < loss L A w :=
  lt_of_lt_of_le (mul_pos (rare_pos u) (no_perfect L A s q g p))
    (compare L A (original L s q p g) u)

def Rate (φ : ℝ → ℝ) : Prop :=
  (∀ w, Law w → ∃ c : ℝ, 0 < c ∧
    ∀ (I : Type) [Fintype I] (A : Plan H I),
      0 < loss L A w ∧ c ≤ A.capacity * φ (loss L A w)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    ∃ A : Plan H Unit, A.capacity * φ ε ≤ C ∧ A.accurate P ε ∧
      ∀ w, Law w → loss L A w ≤ ε)

theorem rate (s : SymmetricOp H) (q : Sharp P) (p : 0 < n) (g : Storage.independent L)
    (e : RankCost.rank H P = n) : Rate L (fun x => (Real.sqrt x)^n) := by
  refine ⟨fun w u => ⟨_,penalty_pos L u,fun _ _ A =>
    ⟨positive L s q p g A u,necessary L s q p g A u⟩⟩,?_⟩
  have d := RankCost.half s q
  rw [e] at d
  obtain ⟨_,C,_,v,h⟩ := d
  refine ⟨C,v,fun ε a b => ?_⟩
  obtain ⟨r,_,l⟩ := h ε a b
  obtain ⟨A,y,z⟩ := Challenge.sufficient r.1
  exact ⟨A,by rw [y]; exact l,z,fun _ u => calibrated L A q (original L s q p g) u z⟩

end ClockNetwork.BinaryStates
