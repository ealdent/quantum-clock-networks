import Formal.ClockOffsetScaling

/-!
For the total Hamiltonian, a measured surplus above
target energy bounds the squared norm outside the correct
clock ray. Allow any finite mixture of unnormalized vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (φ ψ : Source d) (a : ℝ)
def expected (u : Space d (Bank d X) → ℂ) :=
  value (left P d) (right P d) φ ψ (deviceEnergy G d) a u
def ideal := prepare (left P d) (right P d) φ ψ

variable (h : weight φ = 1) (k : weight ψ = 1)
variable (s : SymmetricOp G) (f : Selection.Lower G 1) (ha : 0 ≤ a) (q : Profile)
include h k s f ha

theorem excess (u : Space d (Bank d X) → ℂ) :
    surplus q d δ a * (weight u - Complex.normSq (dot (ideal P φ ψ) u)) ≤
      expected P φ ψ a u - Register.total d δ * weight u := by
  have l : Selection.Lower (deviceEnergy G d) (floorEnergy d) :=
    lower_first _ _ (Selection.lower_pair _ _ (lower_copies G (d-1) f))
  have g := joint_bound _ _ φ ψ _ a (conserves P s d) l ha h k q u
  rw [surplus,← gain,expected,ideal]
  linarith only [g]

theorem certified {ι : Type} [Fintype ι] (u : ι → Space d (Bank d X) → ℂ)
    (m : ∑ i, weight (u i) = 1) (p : 0 < surplus q d δ a) :
    1 - ((∑ i, expected P φ ψ a (u i)) - Register.total d δ) / surplus q d δ a ≤
      ∑ i, Complex.normSq (dot (ideal P φ ψ) (u i)) := by
  have g := sum_le_sum (s:=univ) fun i _ => excess P φ ψ a h k s f ha q (u i)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,m,mul_one] at g
  rw [sub_le_comm,le_div_iff₀ p,mul_comm]
  exact g

end ClockNetwork.Offset
