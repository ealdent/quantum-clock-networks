import Formal.ClockWallMotion

/-!
The unshifted potential counts defects and failed local record tests.
For a frustrated rule there is a lower bound of one on the full
product space. The subtraction in the form is just a scalar shift.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} (f : Policy (graph n) B)

def passesAt (z : Space n q B) (i : ZMod n) :=
  (∀ m b, z.2 i = some (m,b) → b = f i m) ∧
  (∀ j, sees z.2 i j → slot z.2 i j = sent z.2 j) ∧
  (∀ j, (graph n).Adj i j → z.2 i ≠ none → z.2 j ≠ none →
      (sees z.2 i j ↔ ¬sees z.2 j i)) ∧
  (z.2 i ≠ none → limitAt z.1 z.2 i)

def faults (z : Space n q B) := ∑ i, if passesAt f z i then (0:ℝ) else 1

def price (z : Space n q B) := (walls z.1).card + faults f z
def offset (z : Space n q B) := price f z - 1

theorem faults_nn (z : Space n q B) : 0 ≤ faults f z :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem local_tests (z : Space n q B) : faults f z = 0 ↔ ∀ i, passesAt f z i := by
  rw [faults,sum_eq_zero_iff_of_nonneg (by intros; split <;> norm_num)]
  simp

theorem same_tests (z : Space n q B) {i} (h : walls z.1 = {i}) :
    faults f z = penalty f (i,z.2) := by
  apply sum_congr rfl
  intro j _
  have p : passesAt f z j ↔ Pass f (i,z.2) j := by
    simp only [passesAt,Pass,permitted h]
  simp only [p]

variable (p : (n:ZMod q) ≠ 0)
include p

theorem nonnegative (z : Space n q B) : 0 ≤ offset f z := by
  have a : 1 ≤ ((walls z.1).card : ℝ) := by
    exact_mod_cast (card_pos.mpr (unavoidable p z.1))
  exact sub_nonneg.mpr (a.trans (le_add_of_nonneg_right (faults_nn f _)))

theorem exact_min (z : Space n q B) : offset f z = 0 ↔ Legal f z := by
  constructor
  · intro h
    have a : 1 ≤ ((walls z.1).card : ℝ) := by
      exact_mod_cast (card_pos.mpr (unavoidable p z.1))
    rw [offset,price] at h
    have b : ((walls z.1).card:ℝ) = 1 := by linarith [faults_nn f z]
    obtain ⟨i,k⟩ := card_eq_one.mp (show (walls z.1).card = 1 by exact_mod_cast b)
    rw [b,same_tests _ _ k] at h
    exact ⟨i,k,(penalty_zero f (i,z.2)).mp (by linarith)⟩
  rintro ⟨i,k,v⟩
  rw [offset,price,same_tests _ _ k,(penalty_zero f (i,z.2)).mpr v,k,card_singleton]
  simp

variable [NeZero q] [Fintype B]
open scoped ComplexConjugate

def energy (u : Space n q B → ℂ) := Laplacian.energy (Bond f) (offset f) u
def H (u : Space n q B → ℂ) := Laplacian.H (Bond f) (price f) u

omit p in
theorem expectation (u : Space n q B → ℂ) :
    (∑ z, conj (u z) * H f u z).re = weight u + energy f u := by
  rw [H,Laplacian.expectation _ _ (fun _ _ m => m.symm),energy,
    Laplacian.energy,Laplacian.energy,← add_assoc,weight,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by unfold offset; ring

theorem nonneg (u : Space n q B → ℂ) : 0 ≤ energy f u :=
  Laplacian.nonneg _ _ (nonnegative f p) u

theorem eig {u : Space n q B → ℂ} (e : energy f u = 0) : H f u = u := by
  have h := Laplacian.stationary (Bond f) (offset f) (nonnegative f p) e
  funext z
  have k := congrFun h z
  simp only [H,Laplacian.H,offset,Complex.ofReal_sub,Complex.ofReal_one,
    Pi.zero_apply] at k ⊢
  linear_combination k

theorem zero (u : Space n q B → ℂ) :
    energy f u = 0 ↔ (∀ z, ¬Legal f z → u z = 0) ∧
      (∀ a b, Bond f a b → u a = u b) := by
  rw [energy,Laplacian.zero _ _ (nonnegative f p)]
  simp only [Ne,exact_min f p]

end ClockNetwork.Wall
