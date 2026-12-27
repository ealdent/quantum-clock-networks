import Formal.ClockLotSignExact

/-!
A list of at most d plus one positive spacings admits a degree-d polynomial that inverts any power of the cosine deficit on that list. No inversion of measured data occurs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindStep (Pattern Signal)
open LotFrame (Game Ticket Reads Physical Test)
open LagMoment (Terms)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {d : I → Fin 3} {W : Mat Lab}
variable {G H : Game} {p t a u b : ℝ} {n m k i j : ℕ} {S T : Set ℝ}
variable {f g : ℝ → ℝ → ℝ}
open Polynomial
open PortPoly (Witness)
variable {P : ℝ[X]} {A : Finset ℝ}

theorem table (A : Finset ℝ) (F : ℝ → ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ A.card-1 ∧ ∀ u ∈ A, Q.eval u = F u := by
  induction A using Finset.induction_on generalizing F with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert x A g ih =>
    by_cases e : A = ∅
    · subst A
      exact ⟨C (F x),by simp,by simp⟩
    obtain ⟨Q,b,v⟩ := ih (fun u => (F u - F x)/(u-x))
    refine ⟨C (F x)+(X-C x)*Q,?_,?_⟩
    · have a : (X-C x).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le natDegree_X.le (by simp))
      have y := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
      rw [card_insert_of_notMem g]
      refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      omega
    intro z r
    rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C]
    rcases mem_insert.mp r with rfl|w
    · simp
    have d : z ≠ x := by rintro rfl;contradiction
    rw [v z w,mul_div_cancel₀ _ (sub_ne_zero.mpr d)]
    ring

theorem inverse (A : Finset ℝ) (h : ∀ t ∈ A, 0 < PortRead.gain t) (i : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ A.card-1 ∧
      ∀ t ∈ A, PortRead.gain t^i * Q.eval (PortRead.gain t) = 1 := by
  obtain ⟨Q,b,v⟩ := table (A.image PortRead.gain) (fun u => (u^i)⁻¹)
  refine ⟨Q,b.trans (Nat.sub_le_sub_right card_image_le _),fun t y => ?_⟩
  rw [v _ (mem_image_of_mem _ y)]
  exact mul_inv_cancel₀ (pow_pos (h t y) _).ne'

theorem sum {J : Type} (s : Finset J) (F : J → ℝ → ℝ → ℝ) (h : ∀ j ∈ s, Terms n (F j)) :
    Terms n (fun p u => ∑ j ∈ s, F j p u) := by
  induction s using Finset.induction_on with
  | empty => simpa using LagMoment.constant 0 n
  | @insert i s d ih =>
    simp only [sum_insert d]
    exact (h i (by simp)).add (ih fun j e => h j (mem_insert_of_mem e))

theorem insert_power (h : P.natDegree ≤ n) :
    Terms (2*n) (fun p u => PortPoly.overlap p^n * u^n * P.eval u) := by
  have g : (fun p u => PortPoly.overlap p^n * u^n * P.eval u) =
      fun p u => ∑ i ∈ Finset.range (n+1), LagMoment.term (P.coeff i) n (n+i) p u := by
    funext p u
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h),Finset.mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [LagMoment.term,pow_add]
    ring
  rw [g]
  exact sum _ _ (fun i j => .one _ (by omega) (by have := mem_range.mp j;omega) le_rfl)

end ClockNetwork.LotSign
