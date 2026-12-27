import Formal.ClockOverlapPadForm

/-! Every accepted board has a distinct local neighbour at least
as informative. At the fully lit end, parity restores the last lamp.
The comparison quantifies over whole reports and arbitrary worlds. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open Resident.Ring (Mask stripe)
variable {n : ℕ} [NeZero n] {x : Word n} {m k : ℕ} {b : Bool}

theorem consecutive (h : 2 ≤ n) (d : direct x) (b : Bool) (u : m+1 < n) :
    apart (board (line x b m)) (board (line x b (m+1))) := by
  have a := fits_line h d b (m := m) (by omega)
  have c := fits_line h d b u
  let i : Fin n := ⟨m,by omega⟩
  let j : Fin n := ⟨m+1,u⟩
  exact ⟨i,j,by simp [i,j],(flip h a c).mpr (step x b i),(flip_second h a c).mpr (step x b j)⟩

omit [NeZero n] in
theorem mask (x : Word n) (b : Bool) (m : ℕ) :
    unionMask (board (line x b m)) = stripe b (if b then m+1 else m) := by
  funext i
  change (stripe b m i || stripe b (m+1) i) = _
  cases b <;> simp [stripe] <;> omega

/-- The report at s suffices to reconstruct the report at r,
with the two flag patterns specified. -/
def sufficient (s r : Board n) := ∀ v w : World (Fin n),
  view (unionMask s) v = view (unionMask s) w →
  view (unionMask r) v = view (unionMask r) w

omit [NeZero n] in
theorem enough {s r : Board n}
    (t : ∀ i, unionMask r i = true →
      unionMask s i = true ∨ ∀ j, j ≠ i → unionMask s j = true) : sufficient s r := by
  intro v w e
  obtain ⟨p,q,u,_⟩ := Pair.equal.mp e
  exact Pair.equal.mpr ⟨p,q,u,fun i g => (knows_iff _ _ i).mpr (t i g) _ e⟩

/-- For a prefix of ones, extend it unless it fills the ring.
For a prefix of zeroes take the other spatial direction. -/
def richer (n : ℕ) (b : Bool) (m : ℕ) :=
  if (b = true ∧ m+1 < n) ∨ m = 0 then m+1 else m-1

omit [NeZero n] in
theorem next_to (h : 2 ≤ n) (b : Bool) (u : m < n) :
    richer n b m < n ∧ (richer n b m = m+1 ∨ m = richer n b m + 1) := by
  unfold richer
  split <;> omega

omit [NeZero n] in
theorem keeps (x : Word n) (b : Bool) (u : m < n) :
    sufficient (board (line x b (richer n b m))) (board (line x b m)) := by
  apply enough
  intro i v
  rw [mask] at v ⊢
  by_cases l : stripe b (if b then richer n b m+1 else richer n b m) i = true
  · exact Or.inl l
  right
  intro j e
  have t := (not_congr (Fin.ext_iff (a := j) (b := i))).mp e
  cases b <;> simp [richer,stripe] at v l ⊢ <;> split_ifs at * <;> omega

theorem alternative (h : 2 ≤ n) (d : direct x) (b : Bool) (u : m < n) :
    ∃ s, Compact s ∧ apart (board (line x b m)) (board s) ∧
      sufficient (board s) (board (line x b m)) := by
  obtain ⟨p,t⟩ := next_to h b u
  refine ⟨_,fits_line h d b p,?_,keeps x b u⟩
  rcases t with l|l
  · rw [l] at p ⊢
    exact consecutive h d b p
  · apply opposite
    have f : richer n b m+1 < n := l ▸ u
    exact (show board (line x b (richer n b m+1)) = board (line x b m) from
      congrArg (fun j => board (line x b j)) l.symm) ▸ consecutive h d b f

end ClockNetwork.Overlap.Pad
