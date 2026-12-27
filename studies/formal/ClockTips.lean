import Formal.ClockHands
import Formal.ClockSpinForm

/-!
The microscopic Hamiltonian for two hands. Its only position penalty
tests for a hand on a blank site with no particle. Transitions inspect
the site and its neighbours. At a hop, both hands are exchanged across
the bond. At a write, only the indicated hand can enter the new site.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

abbrev Mask := Bool → Bool
def quiet : Mask := fun _ => false

variable {B : Type} {f : Policy (graph n) B} {t j k : ZMod n}
variable {x y : Word (graph n) B} {p : Places n}

inductive Link2 (f : Policy (graph n) B) : Base n B → Base n B → Mask → Prop
  | turn {t k x y p} (m : Turn f t k x y) :
      Link2 f ((t,x),p) ((t,y),take t y k p) (fired t y k p)
  | jump {t x p} (a : x t = none) (b : x (t+1) = none) :
      Link2 f ((t,x),p) ((t+1,x),hop t (t+1) p) quiet

def miss (t : ZMod n) (x : Word (graph n) B) (k : ZMod n) : ℝ :=
  if x k = none ∧ k ≠ t then 1 else 0

def penalty2 (f : Policy (graph n) B) (z : Base n B) : ℝ :=
  penalty f z.1 + ∑ r, miss z.1.1 z.1.2 (z.2 r)

theorem miss_nn (t : ZMod n) (x : Word (graph n) B) (k : ZMod n) :
    0 ≤ miss t x k := by unfold miss; split <;> norm_num

theorem penalty2_nn (f : Policy (graph n) B) (z : Base n B) : 0 ≤ penalty2 f z :=
  add_nonneg (penalty_nn ..) (sum_nonneg fun _ _ => miss_nn ..)

theorem bad_word {z : Base n B} (e : ¬Valid f z.1.1 z.1.2) : penalty2 f z ≠ 0 := by
  have k : 0 < penalty f z.1 :=
    lt_of_le_of_ne (penalty_nn ..) (Ne.symm (mt (penalty_zero f z.1).mp e))
  exact (add_pos_of_pos_of_nonneg k (sum_nonneg fun _ _ => miss_nn ..)).ne'

theorem vacant (e : p ≠ rest t) : penalty2 f ((t,blank (graph n) B),p) ≠ 0 := by
  intro h
  have z := (add_eq_zero_iff_of_nonneg (penalty_nn f (t,blank (graph n) B))
    (sum_nonneg (s:=univ) (fun r _ => miss_nn t (blank (graph n) B) (p r)))).mp h
  apply e; funext r
  have m := (sum_eq_zero_iff_of_nonneg
    (fun r _ => miss_nn t (blank (graph n) B) (p r))).mp z.2 r (mem_univ _)
  simpa [miss,blank,rest] using m

theorem paid {z : Base n B} (h : ValidAt f z) : penalty2 f z = 0 := by
  rw [penalty2,(penalty_zero ..).mpr h.1,zero_add]
  refine sum_eq_zero fun r _ => if_neg (fun e => (h.2 r).lit e.2 e.1)

theorem link_turn (m : Turn f t k x y) :
    ValidAt f ((t,x),p) ↔ ValidAt f ((t,y),take t y k p) := by
  refine ⟨fun a => ⟨a.1.up m,depart a.2 m.1⟩,fun a => ?_⟩
  have v : Valid f t x := a.1.down m.1
  exact ⟨v,(tips_iff v m.1).mp a.2⟩

theorem link_jump (a : x t = none) (b : x j = none) :
    ValidAt f ((t,x),p) ↔ ValidAt f ((j,x),hop t j p) := by
  have z : hop t j p = rest j ↔ p = rest t := by
    constructor
    · intro e; rw [← hop_rest t j] at e
      simpa only [hop_cancel] using congrArg (hop t j) e
    rintro rfl; exact hop_rest ..
  constructor
  · intro v
    have e := v.1.unbound (track n) a
    change x = _ at e; subst x
    have d : p = rest t := unique_tips v.2 (initial_tips _)
    rw [z.mpr d]
    exact ⟨valid_blank ..,initial_tips _⟩
  intro v
  have e := v.1.unbound (track n) b
  change x = _ at e; subst x
  have d : p = rest t := z.mp (unique_tips v.2 (initial_tips _))
  rw [d]
  exact ⟨valid_blank ..,initial_tips _⟩

theorem invariant {u v : Base n B} {m : Mask} (a : Link2 f u v m) :
    ValidAt f u ↔ ValidAt f v := by
  cases a with
  | turn e => exact link_turn e
  | jump e d => exact link_jump e d

def reading (z : Base n B) (r : Bool) := ticks r z.1.1 (z.2 r)

theorem records {u v : Base n B} {m : Mask} (a : Link2 f u v m) (h : ValidAt f u) (r : Bool) :
    reading v r = if m r then reading u r + 1 else reading u r := by
  cases a with
  | turn e => exact advance h.2 e.1 r
  | @jump t x p d _ =>
    have e := h.1.unbound (track n) d
    change x = _ at e; subst x
    have k : p = rest t := unique_tips h.2 (initial_tips _)
    subst p; simp [reading,hop_rest,rest,ticks_self,quiet]

end ClockNetwork.Hands
