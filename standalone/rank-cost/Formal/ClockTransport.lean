import Formal.ClockCarrier

/-!
The lifted Hamiltonian uses the same permitted clock moves. For a move
from x to y a basis vector at p is paired with one at the permuted
position. The inverse move uses the inverse permutation. A dormant
register away from the input cannot store the particle at energy zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Carrier
open Token Relation

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

abbrev Place (G : SimpleGraph V) (B : Type) := State G B × V

variable {i j : V} (L : Lane V i j) (f : Policy G B)

inductive Ride : Place G B → Place G B → Prop
  | up {t k x y p} (m : Turn f t k x y) :
      Ride ((t,x),p) ((t,y),shift L y k p)
  | down {t k x y p} (m : Turn f t k x y) :
      Ride ((t,y),shift L y k p) ((t,x),p)
  | hop {t u : V} {x : Word G B} {p : V} (e : G.Adj t u) (a : x t = none) (b : x u = none) :
      Ride ((t,x),p) ((u,x),p)

def Correct (z : Place G B) := Valid f z.1.1 z.1.2 ∧ EndAt L z.1.2 z.2

variable {L f} {a b : Place G B}

theorem Ride.symm (m : Ride L f a b) : Ride L f b a := by
  cases m with
  | up h => exact .down h
  | down h => exact .up h
  | hop e u v => exact .hop e.symm v u

theorem Ride.projects (m : Ride L f a b) : Link f a.1 b.1 := by
  cases m with
  | up h => exact Or.inl ⟨rfl,_,Or.inl h⟩
  | down h => exact Or.inl ⟨rfl,_,Or.inr h⟩
  | hop e u v => exact Or.inr ⟨rfl,e,u,v⟩

variable [Fintype V] {track : Track G}

theorem Ride.preserves (track : Track G) (m : Ride L f a b) (h : Correct L f a) :
    Correct L f b := by
  have k := m.projects.preserves h.1
  refine ⟨k,?_⟩
  cases m with
  | up e => exact carried e.1 h.2
  | @down t r x y p e =>
    obtain ⟨q,d,_⟩ := end_exists L (k.built track)
    have z : shift L y r p = shift L y r q := h.2.unique (carried e.1 d)
    change EndAt L x p
    rwa [(shift L y r).injective z]
  | hop _ _ _ => exact h.2

def cost (_L : Lane V i j) (f : Policy G B) (z : Place G B) : ℝ :=
  penalty f z.1 + if z.2 ≠ i ∧ z.1.2 z.2 = none then 1 else 0

theorem cost_nn (L : Lane V i j) (f : Policy G B) (z : Place G B) : 0 ≤ cost L f z :=
  add_nonneg (penalty_nn f _) (by split <;> norm_num)

theorem zero_cost (h : Correct L f a) : cost L f a = 0 := by
  have k := (penalty_zero f _).mpr h.1
  rw [cost,k,if_neg (fun n => h.2.lit n.1 n.2),zero_add]

variable [Fintype B]

def energy (L : Lane V i j) (f : Policy G B) (u : Place G B → ℂ) :=
  Laplacian.energy (Ride L f) (cost L f) u

def H (L : Lane V i j) (f : Policy G B) := Laplacian.H (Ride L f) (cost L f)

def flat (L : Lane V i j) (f : Policy G B) (c : ℂ) (z : Place G B) :=
  if Correct L f z then c else 0

theorem flat_zero (track : Track G) (L : Lane V i j) (f : Policy G B) (c : ℂ) :
    energy L f (flat L f c) = 0 := by
  apply (Laplacian.zero _ _ (cost_nn L f) _).mpr
  constructor
  · exact fun _ n => if_neg (mt zero_cost n)
  intro a b m
  have e : Correct L f a ↔ Correct L f b := ⟨m.preserves track,m.symm.preserves track⟩
  simp only [flat,e]

theorem stationary {u : Place G B → ℂ} (h : energy L f u = 0) : H L f u = 0 :=
  Laplacian.stationary _ _ (cost_nn L f) h

theorem unique (track : Track G) (u : Place G B → ℂ) :
    energy L f u = 0 ↔ ∃ c : ℂ, u = flat L f c := by
  constructor
  · intro e
    obtain ⟨pen,step⟩ := (Laplacian.zero _ _ (cost_nn L f) _).mp e
    let c := u ((i,blank G B),i)
    have blank_value (t : V) : u ((t,blank G B),i) = c := by
      refine track.joined (fun a => u ((a,blank G B),i) = c) ⟨i,rfl⟩ ?_ t
      intro a b h adj
      exact (step _ _ (.hop adj rfl rfl)).symm.trans h
    have legal (t : V) (x : Word G B) (p : Grow f univ (blank G B) x) (v : Valid f t x) (r : V) :
        u ((t,x),r) = if EndAt L x r then c else 0 := by
      induction p generalizing r with
      | start =>
        by_cases d : r = i
        · subst r; rw [if_pos (initial ..)]; exact blank_value _
        rw [if_neg (fun h => d (h.unique (initial ..)))]
        apply pen
        have k : penalty f (t,blank G B) = 0 := (penalty_zero _ _).mpr (valid_blank f t)
        change penalty f (t,blank G B) + (if r ≠ i ∧ blank G B r = none then 1 else 0) ≠ 0
        simp [d,k,blank]
      | @add x k _ _ a ih =>
        let y := write f x k
        have move : Move f k x y := ⟨a,rfl⟩
        let p := (shift L y k).symm r
        have m : Ride L f ((t,x),p) ((t,y),r) := by
          have h : Ride L f ((t,x),p) ((t,y),shift L y k p) :=
            .up ⟨move,v.count k move.on⟩
          simpa only [p,Equiv.apply_symm_apply] using h
        have eq : EndAt L x p ↔ EndAt L y r :=
          ⟨fun h => (m.preserves track ⟨v.down move,h⟩).2,fun h => (m.symm.preserves track ⟨v,h⟩).2⟩
        exact (step _ _ m).symm.trans ((ih (v.down move) p).trans
          (by simp only [eq,y]))
    refine ⟨c,?_⟩
    funext z
    obtain ⟨⟨t,x⟩,p⟩ := z
    by_cases v : Valid f t x
    · simpa only [flat,Correct,v,true_and] using legal t x (v.built track) v p
    have n : penalty f (t,x) ≠ 0 := mt (penalty_zero _ _).mp v
    have q : cost L f ((t,x),p) ≠ 0 := by
      unfold cost
      exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (penalty_nn f _) n.symm)
        (by split <;> norm_num)).ne'
    rw [pen _ q,flat,if_neg (fun h => v h.1)]
  rintro ⟨c,rfl⟩; exact flat_zero track _ _ _

end ClockNetwork.Carrier
