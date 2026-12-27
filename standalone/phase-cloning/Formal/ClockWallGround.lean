import Formal.ClockWallEnergy

/-!
No upper bound on the number of defects is imposed. When the size
and number of colors are coprime, all blank states with one defect
communicate. This fixes every ground amplitude on the raw basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} (f : Policy (graph n) B)

def origin (t : ZMod n) (c : ZMod q) (B : Type) : Space n q B :=
  (texture t c,blank (graph n) B)

def flat (c : ℂ) (z : Space n q B) := if Legal f z then c else 0

theorem lift_turn {a : Paint n q} {i t : ZMod n} {x y : Word (graph n) B}
    (k : walls a = {t}) (e : Turn f t i x y) : Bond f (a,x) (a,y) :=
  Or.inl ⟨rfl,i,Or.inl ((write_eq k).mpr e)⟩

theorem to_blank {a : Paint n q} {t : ZMod n} {x : Word (graph n) B}
    (k : walls a = {t}) (v : Valid f t x) {Y : Type} (u : Space n q B → Y)
    (e : ∀ y z, Bond f y z → u y = u z) :
    u (a,x) = u (a,blank (graph n) B) := by
  have g := v.built (track n)
  induction g with
  | start => rfl
  | @add y i _ _ s ih =>
    have m : Move f i y (write f y i) := ⟨s,rfl⟩
    exact (e _ _ (lift_turn f k (i:=i) ⟨m,v.count i m.on⟩)).symm.trans (ih (v.down m))

theorem to_origin (z : Space n q B) (v : Legal f z) {Y : Type}
    (u : Space n q B → Y) (e : ∀ x y, Bond f x y → u x = u y) :
    ∃ t c, u z = u (origin t c B) := by
  obtain ⟨a,x⟩ := z
  obtain ⟨t,k,d⟩ := v
  change walls a = {t} at k
  have h : a = texture t (a t) := recover a t fun j p => by
    rw [← mem_walls,k,mem_singleton]; exact p
  exact ⟨t,a t,(to_blank f k d u e).trans (congrArg (fun v => u (v,blank (graph n) B)) h)⟩

variable [NeZero q] (size : 1 < q) (c : n.Coprime q)
include size c

theorem connected {Y : Type} (u : Space n q B → Y)
    (e : ∀ x y, Bond f x y → u x = u y) (z : Space n q B) (v : Legal f z) :
    u z = u (origin 0 0 B) := by
  have g (k : ℕ) : u (origin (k:ZMod n) (k:ZMod q) B) = u (origin 0 0 B) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,Nat.cast_succ]
      exact (e (origin k k B) (origin (k+1) (k+1) B) (Or.inr ⟨rfl,(k:ZMod n),
        Or.inl (turn_color _ _ (twist size c)),rfl,rfl⟩)).symm.trans ih
  obtain ⟨i,j,h⟩ := to_origin f z v u e
  obtain ⟨k,rfl,rfl⟩ := both c i j
  exact h.trans (g k)

variable [Fintype B]

omit c size in
theorem flat_zero (p : (n:ZMod q) ≠ 0) (a : ℂ) :
    energy f (flat f a : Space n q B → ℂ) = 0 := by
  apply (zero f p _).mpr
  exact ⟨fun _ h => if_neg h,fun _ _ k => if_congr ⟨k.preserves,k.symm.preserves⟩ rfl rfl⟩

omit [NeZero q] [Fintype B] c size in
theorem starts (p : (n:ZMod q) ≠ 0) (a : ℂ) (t : ZMod n) (d : ZMod q) :
    flat f a (origin t d B) = a := if_pos ⟨t,one _ _ p,valid_blank ..⟩

theorem unique (u : Space n q B → ℂ) : energy f u = 0 ↔ ∃! a, u = flat f a := by
  have d := twist size c
  constructor
  · intro h
    obtain ⟨p,e⟩ := (zero f d _).mp h
    refine ⟨u (origin 0 0 B),?_,?_⟩
    · funext z
      unfold flat; split
      · exact connected f size c u e z (by assumption)
      exact p _ (by assumption)
    rintro y hy; rw [hy,starts f d]
  rintro ⟨a,rfl,_⟩; exact flat_zero f d a

end ClockNetwork.Wall
