import Formal.ClockOverlapCopies

/-! The exact boundary for repeated independent copies with a common
but unnamed bank convention. This is a statement about full matrix
data, independent of the dimension or the rank of the state. -/
noncomputable section
namespace ClockNetwork.Overlap.Tomography
open Finset
variable {I : Type} (s : I → I) (x y : I → ℂ)

def even (i : I) := x i + x (s i)
def odd (i : I) := x i - x (s i)
def double (i j : I) := x i * x j + x (s i) * x (s j)

theorem factor (i j : I) :
    odd s x i * odd s x j = 2 * double s x i j - even s x i * even s x j := by
  unfold odd double even
  ring

theorem rank_one (a b : I → ℂ) (h : ∀ i j, a i * a j = b i * b j) :
    a = b ∨ a = -b := by
  by_cases t : ∀ i, b i = 0
  · left
    funext i
    have u := h i i
    simp [t] at u
    exact u.trans (t i).symm
  push_neg at t
  obtain ⟨i,ne⟩ := t
  have eq : (a i - b i) * (a i + b i) = 0 := by linear_combination h i i
  rcases mul_eq_zero.mp eq with k|k
  · left
    funext j
    exact mul_left_cancel₀ ne (by rw [← h i j,sub_eq_zero.mp k])
  · right
    funext j
    apply mul_left_cancel₀ ne
    have u := h i j
    rw [add_eq_zero_iff_eq_neg.mp k,neg_mul] at u
    rw [Pi.neg_apply,mul_neg,← u,neg_neg]

/-- The entries can index classical probabilities, or the row and
column indices of a density matrix. The same swap acts on both copies. -/
theorem exactly (inv : Function.Involutive s) :
    even s x = even s y ∧ double s x = double s y ↔ x = y ∨ x = y ∘ s := by
  constructor
  · rintro ⟨u,v⟩
    have t : ∀ i j, odd s x i * odd s x j = odd s y i * odd s y j := by
      intro i j; rw [factor,factor,u,v]
    rcases rank_one _ _ t with k|k
    · left
      funext i
      have a := congrFun u i
      have b := congrFun k i
      unfold even at a
      unfold odd at b
      linear_combination (a+b)/2
    · right
      funext i
      have a := congrFun u i
      have b := congrFun k i
      unfold even at a
      simp only [odd,Pi.neg_apply] at b
      rw [Function.comp_apply]
      linear_combination (a+b)/2
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · exact ⟨by funext i; simp [even,inv i,add_comm],
        by funext i j; simp [double,inv i,inv j,add_comm]⟩

def many {m : ℕ} (i : Fin m → I) := (∏ j, x (i j)) + (∏ j, x (s (i j)))

theorem complete (inv : Function.Involutive s) (one : even s x = even s y)
    (two : double s x = double s y) (m : ℕ) (i : Fin m → I) :
    many s x i = many s y i := by
  rcases (exactly s x y inv).mp ⟨one,two⟩ with rfl|rfl
  · rfl
  · simp [many,inv _,add_comm]

end ClockNetwork.Overlap.Tomography
