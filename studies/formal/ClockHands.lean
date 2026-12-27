import Formal.ClockCarrier
import Formal.ClockCount

/-!
Two mobile registers, one for each direction, travel with the particle
when unbound. Each then follows the growing tip of its own arm. The
particle site itself can never receive a message. Thus the cut in each
lane is local and moves with the particle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Carrier

def prev (r : Bool) (k : ZMod n) := if r then k-1 else k+1

def path (r : Bool) (t : ZMod n) : Lane (ZMod n) t (prev r t) where
  step u v := u = prev r v ∧ v ≠ t
  start _ a := a.2 rfl
  finish v a := a.2 (by
    have k := a.1
    cases r <;> simp [prev] at k <;> exact k.symm)
  singleIn a b := a.1.trans b.1.symm
  singleOut a b := by
    have k := a.1.symm.trans b.1
    cases r <;> simpa [prev] using k

def ticks (r : Bool) (t k : ZMod n) : ℕ := if r then pos t k else pos k t

abbrev Places (n : ℕ) := Bool → ZMod n

abbrev Base (n : ℕ) [NeZero n] [Fact (2 < n)] (B : Type) :=
  State (graph n) B × Places n

variable {B : Type} {x y : Word (graph n) B} {t k : ZMod n} {f : Policy (graph n) B}

def rest (t : ZMod n) : Places n := fun _ => t

def start (B : Type) (t : ZMod n) : Base n B := ((t,blank (graph n) B),rest t)

def atTips (t : ZMod n) (x : Word (graph n) B) (p : Places n) :=
  ∀ r, EndAt (path r t) x (p r)

def ValidAt (f : Policy (graph n) B) (z : Base n B) :=
  Valid f z.1.1 z.1.2 ∧ atTips z.1.1 z.1.2 z.2

def hop (t j : ZMod n) (p : Places n) : Places n :=
  fun r => Equiv.swap t j (p r)

def take (t : ZMod n) (y : Word (graph n) B) (k : ZMod n) (p : Places n) : Places n :=
  fun r => shift (path r t) y k (p r)

/-- The gate is applied only to a register entering its new site. -/
def fired (t : ZMod n) (y : Word (graph n) B) (k : ZMod n)
    (p : Places n) (r : Bool) :=
  decide (Goes (path r t) y (p r) k)

omit [Fact (2 < n)] [NeZero n] in
theorem ticks_self (r : Bool) (t : ZMod n) : ticks r t t = 0 := by simp [ticks,here]

theorem ticks_prev (r : Bool) (e : t ≠ k) :
    ticks r t (prev r k) + 1 = ticks r t k := by
  cases r
  · exact succ_step e
  exact pred_step e

theorem initial_tips (t : ZMod n) : atTips t (blank (graph n) B) (rest t) :=
  fun _ => initial _ _ _

theorem unique_tips {p q : Places n} (a : atTips t x p) (b : atTips t x q) : p = q :=
  funext fun r => (a r).unique (b r)

theorem depart {p : Places n} (a : atTips t x p) (m : Move f k x y) :
    atTips t y (take t y k p) := fun r => carried m (a r)

theorem take_left (t : ZMod n) (y : Word (graph n) B) (k : ZMod n) (p : Places n) :
    ∃ q, take t y k q = p :=
  ⟨fun r => (shift (path r t) y k).symm (p r),funext fun _ => Equiv.apply_symm_apply ..⟩

theorem take_inj (t : ZMod n) (y : Word (graph n) B) (k : ZMod n) :
    Function.Injective (take t y k) := by
  intro p q h; exact funext fun r => (shift (path r t) y k).injective (congrFun h r)

theorem tips_iff {p : Places n} (v : Valid f t x) (m : Move f k x y) :
    atTips t y (take t y k p) ↔ atTips t x p := by
  refine ⟨fun h r => ?_,fun h => depart h m⟩
  obtain ⟨z,e,_⟩ := end_exists (path r t) (v.built (track n))
  have d : p r = z := (shift (path r t) y k).injective ((h r).unique (carried m e))
  rwa [d]

theorem advance {p : Places n} (a : atTips t x p) (m : Move f k x y) (r : Bool) :
    ticks r t (take t y k p r) =
      if fired t y k p r then ticks r t (p r) + 1 else ticks r t (p r) := by
  by_cases h : ∃ z, Goes (path r t) y z k
  · obtain ⟨z,d⟩ := h
    have u : p r ≠ k := by
      intro e
      have zt : p r ≠ t := e ▸ d.1.2
      exact (a r).lit zt (by rw [e]; exact m.1.1)
    simp only [take,shift_eq d,fired,decide_eq_true_eq]
    by_cases e : p r = z
    · rw [if_pos (by rw [e]; exact d),e,Equiv.swap_apply_left]
      rw [show z = prev r k from d.1.1,ticks_prev r (Ne.symm d.1.2)]
    rw [if_neg (fun w => e (w.inp d)),Equiv.swap_apply_of_ne_of_ne e u]
  have no : ¬Goes (path r t) y (p r) k := fun e => h ⟨_,e⟩
  simp only [take,shift,dif_neg h,Equiv.refl_apply,fired,decide_eq_true_eq,if_neg no]

omit [NeZero n] [Fact (2 < n)] in
theorem hop_rest (t j : ZMod n) : hop t j (rest t) = rest j :=
  funext fun _ => Equiv.swap_apply_left ..

omit [NeZero n] [Fact (2 < n)] in
theorem hop_cancel (t j : ZMod n) (p : Places n) : hop t j (hop t j p) = p :=
  funext fun _ => Equiv.swap_apply_self ..

end ClockNetwork.Hands
