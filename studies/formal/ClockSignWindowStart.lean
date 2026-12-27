import Formal.ClockSignWindowUnitary

/-!
An unknown origin can be any unitary commuting with the step. The same detector works for all origins and both signs. In dimension one every normalized list is the same list of rays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

theorem inverse_commute (u : BasisChange U) (h : Commute V U) :
    Commute V U.conjTranspose := by
  have a : U.conjTranspose*U=1 := u
  have b := Matrix.mul_eq_one_comm.mp a
  calc
    V * U.conjTranspose = (U.conjTranspose*U)*V*U.conjTranspose := by rw [a,one_mul]
    _ = U.conjTranspose*V := by
      rw [mul_assoc _ U V,← h.eq,mul_assoc, mul_assoc V, b,mul_one]

theorem start (h : Commute V U) (x : X → ℂ) (i : ℕ) :
    run U (V *ᵥ x) i = V *ᵥ run U x i := by
  rw [run,run,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(h.pow_right i).eq]

theorem absorb (h : Commute V U) (W : Mat X) (x : X → ℂ) (n : ℕ) :
    view (sectionOf (run U (V *ᵥ x)) n) W =
      view (sectionOf (run U x) n) (W*V) := by
  funext i
  rw [view,view,sectionOf,sectionOf,send,send,start h,Matrix.mulVec_mulVec]

def score (M : Operator (Fin n → X)) (U : Mat X) (x : X → ℂ) (V W : Mat X) :=
  RayFrame.chance M (sectionOf (run U (V *ᵥ x)) n)
    (sectionOf (run U.conjTranspose (V *ᵥ x)) n) W

theorem origin (u : BasisChange U) (h : Commute V U)
    (M : Operator (Fin n → X)) (x : X → ℂ) (W : Mat X) :
    score M U x V W = RayFrame.chance M (sectionOf (run U x) n)
      (sectionOf (run U.conjTranspose x) n) (W*V) := by
  rw [score,RayFrame.chance,RayFrame.chance,RayFrame.rate,RayFrame.rate,absorb h,absorb (inverse_commute u h)]

theorem hidden (u : BasisChange U) (x : X → ℂ) (n : ℕ) :
    Direction U x n ↔ ∃ M : Operator (Fin n → X), Fits M ∧
      ∀ V W, BasisChange V → Commute V U → BasisChange W → 1/2 < score M U x V W := by
  constructor
  · rintro ⟨M,h,q⟩
    refine ⟨M,h,fun V W v e w => ?_⟩
    rw [origin u e]
    exact q _ (UnitaryAverage.compose w v)
  rintro ⟨M,h,q⟩
  refine ⟨M,h,fun W w => ?_⟩
  have p := q 1 W (UnitaryAverage.identity _) (Commute.one_left _) w
  rwa [origin u (Commute.one_left U),mul_one] at p

theorem trivial (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ 1) : RayFrame.Same f g := by
  have r (a : ℕ → X → ℂ) (h : Orbit a) (n : ℕ) (i j : X) :
      ray (a n) i j = 1 := by
    rw [Fintype.card_le_one_iff.mp b j i]
    have p := h.normal n
    rw [dot,sum_eq_single_of_mem i (mem_univ _) (fun k _ e =>
      (e (Fintype.card_le_one_iff.mp b k i)).elim)] at p
    rw [ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,mul_comm,p]
  refine ⟨1,UnitaryAverage.identity _,fun n => ?_⟩
  rw [changeBasis,one_mul,Matrix.conjTranspose_one,mul_one]
  ext i j
  rw [r _ u,r _ v]

end ClockNetwork.SignWindow
