import Formal.ClockLagShapePower

/-!
The existence of a strict advantage is independent of the overall spacing scale. Every attainable power law has a unique odd exponent given by the least feasible comparison degree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

theorem least (h : Test S U n k) : ∃ m ≤ k, Least S U n m := by
  have z : ∃ m, Test S U n m := ⟨k,h⟩
  exact ⟨Nat.find z,Nat.find_min' z h,Nat.find_spec z,fun _ => Nat.find_min z⟩

theorem feasible (d : Domain S U) (s : Short t) (n : ℕ) :
    (LotFrame.Reads S (steps U t) n ↔ Test S U n (n-3)) ∧
    (LotFrame.Physical S (steps U t) n ↔ Test S U n (n-3)) :=
  ⟨⟨test d s,fun h => LotFrame.forget (physical d s h)⟩,
    ⟨fun h => test d s (LotFrame.forget h),physical d s⟩⟩

theorem exponent (r : Rate S U n k) (v : Rate S U n m) : m ≤ k := by
  obtain ⟨c,h,_,_,g⟩ := r
  obtain ⟨_,_,C,y,b⟩ := v
  by_contra! i
  let τ := min 1 (c/(2*C))
  have s : Short τ := ⟨lt_min one_pos (by positivity),
    (min_le_left _ _).trans (by linarith [Real.pi_gt_three])⟩
  have a : C*τ ≤ c/2 := by
    have x := (le_div_iff₀ (show 0 < 2*C by positivity)).mp
      (show τ ≤ c/(2*C) from min_le_right _ _)
    linarith only [x]
  obtain ⟨G,p,_,w⟩ := (g _ s).1
  obtain ⟨u,l,z,q,W,j,e⟩ := (b _ s).2 G p
  have f := add_le_add_iff_left (1/2:ℝ) |>.mp (((w z q).average l j 0).trans e)
  have z : τ^m ≤ τ^(k+1) :=
    pow_le_pow_of_le_one s.1.le (min_le_left _ _) i
  have r := f.trans (mul_le_mul_of_nonneg_left z y.le)
  rw [pow_succ,mul_comm (τ^k),← mul_assoc] at r
  have o := le_of_mul_le_mul_right r (pow_pos s.1 k)
  linarith

theorem unique (r : Rate S U n k) (v : Rate S U n m) : k = m :=
  le_antisymm (exponent v r) (exponent r v)

theorem classify (d : Domain S U) (n k : ℕ) :
    Rate S U n k ↔ ∃ m ≤ n-3, Least S U n m ∧ k = 2*m+3 := by
  constructor
  · intro r
    have z : LotFrame.Physical S (steps U 1) n := by
      obtain ⟨c,p,_,_,v⟩ := r
      have s : Short 1 := ⟨one_pos,by linarith [Real.pi_gt_three]⟩
      obtain ⟨G,w,g,y⟩ := (v 1 s).1
      refine ⟨G,w,g,fun p a z b t W u => ?_⟩
      obtain ⟨h,j⟩ := y z b p a t W u
      rw [one_pow,mul_one] at h j
      exact ⟨h.trans_lt (sub_lt_self _ (by positivity)),(lt_add_of_pos_right _ (by positivity)).trans_le j⟩
    obtain ⟨m,b,h⟩ := least ((feasible d ⟨one_pos,by linarith [Real.pi_gt_three]⟩ n).2.mp z)
    exact ⟨m,b,h,unique r (sharp d h)⟩
  rintro ⟨m,_,h,rfl⟩
  exact sharp d h

theorem scale_free (d : Domain S U) (s : Short t) (n : ℕ) :
    LotFrame.Reads S (steps U t) n ↔ ∃ k, Rate S U n k := by
  constructor
  · intro r
    obtain ⟨m,_,h⟩ := least (test d s r)
    exact ⟨_,sharp d h⟩
  rintro ⟨k,r⟩
  obtain ⟨m,_,h,_⟩ := (classify d n k).mp r
  exact LotFrame.forget (physical d s h.1)

end ClockNetwork.LagShape
