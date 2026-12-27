import Formal.ClockOffsetTriangle

/-!
A level k write leads to (k+1,i) or (k+1,i+1).
The blank has a single successor. An explicit Boolean
adjacency now represents the physical shape Laplacian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

open Token Circle
variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def isTile (p : Tile n) (k i : ℕ) : Bool :=
  match p with
  | none => false
  | some g => decide (hi g = k ∧ lo g = i)

def rises (p q : Tile n) : Bool :=
  match p with
  | none => isTile q 1 0
  | some g => isTile q (hi g+1) (lo g) || isTile q (hi g+1) (lo g+1)

def adjacentTile (p q : Tile n) : Bool := rises p q || rises q p

omit [NeZero n] [Fact (2 < n)] in
theorem same_tile (p : Tile n) {k i : ℕ} (a : k < n) (b : i < k) :
    isTile p k i ↔ p = some ⟨⟨k,a⟩,⟨i,b⟩⟩ := by
  rcases p with _|⟨⟨r,hr⟩,⟨j,hj⟩⟩
  · simp [isTile]
  rw [isTile,decide_eq_true_eq]
  constructor
  · rintro ⟨e,g⟩
    change r=k at e
    change j=i at g
    subst k i
    rfl
  intro h
  have e : (⟨⟨r,hr⟩,⟨j,hj⟩⟩ : Gap n) = ⟨⟨k,a⟩,⟨i,b⟩⟩ := Option.some.inj h
  rw [e]
  exact ⟨rfl,rfl⟩

omit [NeZero n] [Fact (2 < n)] in
theorem too_high (p : Tile n) {k : ℕ} (a : ¬k < n) (i : ℕ) : isTile p k i = false := by
  rcases p with _|g
  · rfl
  have h : hi g ≠ k := fun e => a (e ▸ (margins g).2)
  simp [isTile,h]

theorem rise_iff (p q : Tile n) :
    rises p q ↔ Layer.grow (0:ZMod n) (tile p).val (tile q).val := by
  rcases p with _|g
  · have e := (Fact.out : 2 < n)
    change isTile q 1 0 ↔ Layer.grow _ (blank _ _) _
    have k : 1 < n := by omega
    rw [Layer.only_first,tile_eq q k (by decide),same_tile q k (by decide)]
  obtain ⟨k,h⟩ := margins g
  rw [at_level,Layer.options _ h k,rises,Bool.or_eq_true]
  by_cases b : hi g+1 < n
  · have c : lo g < hi g+1 := by omega
    have f : lo g+1 < hi g+1 := by omega
    rw [tile_eq q b c,tile_eq q b f,same_tile q b c,same_tile q b f,and_iff_right b]
  simp [too_high q b,b]

theorem edge_iff (p q : Tile n) :
    move (tile p) (tile q) ↔ adjacentTile p q := by
  simp [adjacentTile,rise_iff,move,arm,Link,Layer.grow,exists_or,Resonance.rule]

end ClockNetwork.Offset
