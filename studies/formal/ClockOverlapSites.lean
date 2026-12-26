import Formal.ClockOverlapCover

/-! Sharp cost for a fixed collection of diagonal probes. Their
outcomes on a single pair, and their separate probabilities, give
different access on odd rings. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

open Resident.Ring (back ahead)

def Covers (S : Finset (Fin n)) := ∀ i, i ∈ S ∨ back i ∈ S

def Decides (S : Finset (Fin n)) := ∃ g : (Fin n → Prop) → Prop,
  ∀ a b : Legal n, b = shift a ∨ b = shift.symm a →
    (g (fun i => i ∈ S ∧ mismatch i a b) ↔ b = shift.symm a)

theorem hits (h : 2 ≤ n) (S : Finset (Fin n)) : Decides S ↔ Covers S := by
  constructor
  · rintro ⟨g,u⟩ i
    by_contra! d
    obtain ⟨a,z,v⟩ := missed h S i d.1 d.2
    have eq : (fun i => i ∈ S ∧ mismatch i a (shift a)) =
        fun i => i ∈ S ∧ mismatch i a (shift.symm a) :=
      funext fun k => propext (and_congr_right (v k))
    have r := u a _ (Or.inl rfl)
    rw [eq] at r
    exact z ((r.mp ((u a _ (Or.inr rfl)).mpr rfl)).symm)
  · intro t
    refine ⟨fun q => ∃ i, q i,?_⟩
    rintro a b (rfl|rfl)
    · exact iff_of_false (by rintro ⟨_,_,p⟩; exact p rfl) (separate h _)
    · refine iff_of_true ?_ rfl
      rcases t (Book.site a) with e|e
      · exact ⟨_,e,(detects h a _).mpr (Or.inl rfl)⟩
      · exact ⟨_,e,(detects h a _).mpr (Or.inr (Ring.ahead_back _).symm)⟩

theorem needed (h : 2 ≤ n) {S : Finset (Fin n)} (t : Decides S) :
    (n+1)/2 ≤ S.card := by
  have k : univ ⊆ S ∪ S.image ahead := by
    intro i _
    rcases (hits h S).mp t i with u|u
    · exact mem_union_left _ u
    · exact mem_union_right _ (mem_image.mpr ⟨_,u,Ring.ahead_back _⟩)
  have v := (card_le_card k).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at v
  have w : (S.image ahead).card ≤ S.card := card_image_le
  omega

def alternating (n : ℕ) := univ.filter fun i : Fin n => i.val % 2 = 0

theorem enough (h : 2 ≤ n) :
    Decides (alternating n) ∧ (alternating n).card = (n+1)/2 := by
  have t : Decides (alternating n) := by
    rw [hits h]
    intro i
    by_cases p : i.val % 2 = 0
    · left; simp [alternating,p]
    right
    have u : i.val ≠ 0 := by omega
    simp only [alternating,mem_filter,mem_univ,true_and,back,if_neg u]
    omega
  refine ⟨t,le_antisymm ?_ (needed h t)⟩
  let g (i : Fin n) : Fin ((n+1)/2) := ⟨i.val/2,by omega⟩
  rw [← Fintype.card_fin ((n+1)/2),← card_univ]
  apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
  intro i a j b z
  have q : i.val/2 = j.val/2 := congrArg Fin.val z
  simp [alternating] at a b
  exact Fin.ext (by omega)

theorem disjoint (h : 2 ≤ n) (e : n % 2 = 0) :
    Reads (fun i : Fin n => if i ∈ alternating n then 1 else 0) := by
  rw [reads_iff h]
  intro i
  simp only [alternating,mem_filter,mem_univ,true_and,back]
  split_ifs <;> norm_num <;> omega

theorem only_half (h : 2 ≤ n) (e : n % 2 = 1) {w : Fin n → ℝ} (t : Reads w) :
    ∀ i, w i = 1/2 := by
  have r := (reads_iff h w).mp t
  have p (k : ℕ) (u : k < n) :
      w ⟨k,u⟩ = if k % 2 = 0 then w 0 else 1-w 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have a : k < n := by omega
      have b := r ⟨k+1,u⟩
      rw [show back (⟨k+1,u⟩ : Fin n) = ⟨k,a⟩ by simp [back],ih a] at b
      split_ifs at b ⊢ <;> first | omega | linarith
  have u : n - 1 < n := by omega
  have b := r 0
  rw [show back (0 : Fin n) = ⟨n-1,u⟩ from rfl,p (n-1) u,if_pos (by omega)] at b
  rintro ⟨k,v⟩
  rw [p]
  split <;> linarith

end ClockNetwork.Overlap.Network
