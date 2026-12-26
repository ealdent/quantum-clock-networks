import Formal.ClockInterveneFrontierSix

/-! A minimal number of distinct sums forces the rank of each energy in the sorted list. This uses only the strict increase along each row and column. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
def below [Fintype X] (G : X → ℝ) (x : X) := ((spectrum G).filter (· < G x)).card

theorem below_lt [Fintype X] {G : X → ℝ} {x y : X} (h : G x < G y) :
    below G x < below G y := by
  apply card_lt_card
  have u : (spectrum G).filter (· < G x) ⊆ (spectrum G).filter (· < G y) :=
    fun _ p => mem_filter.mpr ⟨(mem_filter.mp p).1,lt_trans (mem_filter.mp p).2 h⟩
  exact (ssubset_iff_of_subset u).mpr ⟨_,mem_filter.mpr ⟨member G x,h⟩,by simp⟩

theorem below_bound [Fintype X] (G : X → ℝ) (x : X) :
    below G x < (spectrum G).card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨_,member G x,by simp⟩

theorem same_rank [Fintype X] {G : X → ℝ} {x y : X} (h : below G x = below G y) :
    G x = G y := by
  rcases lt_trichotomy (G x) (G y) with t|t|t
  · exact ((below_lt t).ne h).elim
  · exact t
  exact ((below_lt t).ne h.symm).elim

variable {a b : ℕ}

theorem rise {g : Fin a → ℕ} (p : StrictMono g) (i j : Fin a) (h : i ≤ j) :
    g i + j.val ≤ g j + i.val := by
  cases a
  · exact Fin.elim0 i
  induction j using Fin.inductionOn generalizing i
  · have : i = 0 := le_antisymm h (Fin.zero_le _)
    simp [this]
  rename_i j ih
  by_cases e : i = j.succ
  · rw [e]
  have hj : j.succ.val = j.val + 1 := rfl
  have hc : j.castSucc.val = j.val := rfl
  have v := ih i (by omega)
  have w := p (Fin.castSucc_lt_succ j)
  omega

variable {h : Fin a → ℝ} {k : Fin b → ℝ}
theorem ranked (p : StrictMono h) (q : StrictMono k)
    (z : (spectrum (sumLaw h k)).card ≤ a+b-1) (i : Fin a) (j : Fin b) :
    below (sumLaw h k) (i,j) = i.val+j.val := by
  let r := below (sumLaw h k)
  have l (y : Fin b) : StrictMono fun x => r (x,y) := fun _ _ t =>
    below_lt (by simp only [sumLaw]; exact add_lt_add_right (p t) _)
  have m (x : Fin a) : StrictMono fun y => r (x,y) := fun _ _ t =>
    below_lt (by simp only [sumLaw]; exact add_lt_add_left (q t) _)
  have ia := i.isLt
  have jb := j.isLt
  let u : Fin a := ⟨0,by omega⟩
  let v : Fin b := ⟨0,by omega⟩
  let w : Fin a := ⟨a-1,by omega⟩
  let x : Fin b := ⟨b-1,by omega⟩
  have A := rise (l v) u i (Nat.zero_le _)
  have B := rise (m i) v j (Nat.zero_le _)
  have C := rise (l j) i w (show i.val ≤ a-1 by omega)
  have D := rise (m w) j x (show j.val ≤ b-1 by omega)
  have E := (below_bound (sumLaw h k) (w,x)).trans_le z
  dsimp [u,v,w,x,r] at *
  omega
end Frontier

end ClockNetwork.Intervene.Visibility
