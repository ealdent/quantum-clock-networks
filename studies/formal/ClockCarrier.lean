import Formal.ClockTokenLaw

/-!
A separate particle can carry one quantum payload. Its spin is untouched.
A chosen spatial route has no forks. An activation swaps two positions
exactly when its new receipt is from the preceding site on this route.
The route is a supplied communication device, not a clock schedule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Carrier
open Token Relation

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

structure Lane (V : Type) (i j : V) where
  step : V → V → Prop
  start : ∀ u, ¬step u i
  finish : ∀ v, ¬step j v
  singleIn : ∀ {u v k}, step u k → step v k → u = v
  singleOut : ∀ {u v k}, step k u → step k v → u = v

variable {i j : V} (L : Lane V i j)

def Goes (x : Word G B) (a b : V) : Prop := L.step a b ∧ sees x b a

def EndAt (x : Word G B) (p : V) : Prop :=
  ReflTransGen (Goes L x) i p ∧ ∀ k, ¬Goes L x p k

variable {L} {x y : Word G B} {k p u v : V}

omit [DecidableEq V] in
section

theorem Goes.out (a : Goes L x k u) (b : Goes L x k v) : u = v :=
  L.singleOut a.1 b.1

theorem Goes.inp (a : Goes L x u k) (b : Goes L x v k) : u = v :=
  L.singleIn a.1 b.1

theorem EndAt.reach (h : EndAt L x p) (a : ReflTransGen (Goes L x) i k) :
    ReflTransGen (Goes L x) k p := by
  induction a with
  | refl => exact h.1
  | @tail u w _ e ih =>
    rcases ih.cases_head with rfl|⟨b,f,hb⟩
    · exact (h.2 w e).elim
    rw [e.out f]; exact hb

theorem EndAt.unique (a : EndAt L x u) (b : EndAt L x v) : u = v := by
  rcases (b.reach a.1).cases_head with e|⟨k,h,_⟩
  · exact e
  exact (a.2 k h).elim

theorem EndAt.lit (h : EndAt L x p) (e : p ≠ i) : x p ≠ none := by
  obtain ⟨_,_,a⟩ := h.1.cases_tail.resolve_left e
  exact sees_active a.2

theorem initial (L : Lane V i j) (G : SimpleGraph V) (B : Type) :
    EndAt L (blank G B) i := ⟨.refl,fun _ e => e.2 rfl⟩

theorem delivered : EndAt L x j ↔ ReflTransGen (Goes L x) i j :=
  ⟨And.left,fun a => ⟨a,fun _ b => L.finish _ b.1⟩⟩

theorem same_end {C : Type} {y : Word G C} (s : Same x y) :
    EndAt L x p ↔ EndAt L y p := by
  have e : Goes L x = Goes L y := by
    funext u v; exact propext (and_congr_right fun _ => s.2 v u)
  rw [EndAt,EndAt,e]

end

def shift (L : Lane V i j) (y : Word G B) (k : V) : Equiv.Perm V :=
  if h : ∃ z, Goes L y z k then Equiv.swap h.choose k else Equiv.refl _

theorem shift_eq (a : Goes L y u k) : shift L y k = Equiv.swap u k := by
  have e : ∃ z, Goes L y z k := ⟨u,a⟩
  rw [shift,dif_pos e,e.choose_spec.inp a]

variable {f : Policy G B}

theorem kept (m : Move f k x y) (z : Goes L x u v) : Goes L y u v := by
  have n : v ≠ k := by rintro rfl; exact sees_active z.2 m.1.1
  exact ⟨z.1,by rw [sees,slot_congr (m.elsewhere n)]; exact z.2⟩

theorem carried (m : Move f k x y) (a : EndAt L x p) : EndAt L y (shift L y k p) := by
  have visits := ReflTransGen.mono (fun _ _ => kept (L := L) m) a.1
  have other (v : V) (e : Goes L y p v) : v = k := by
    by_contra ne
    apply a.2 v
    exact ⟨e.1, by rw [sees,← slot_congr (m.elsewhere ne)]; exact e.2⟩
  by_cases h : ∃ u, Goes L y u k
  · obtain ⟨u,z⟩ := h
    rw [shift_eq z]
    by_cases b : p = u
    · subst p; rw [Equiv.swap_apply_left]
      exact ⟨visits.tail z,fun v e => e.2 (m.unseen v)⟩
    have n : p ≠ k := by
      rintro rfl
      exact a.lit (fun eq => L.start u (eq ▸ z.1)) m.1.1
    rw [Equiv.swap_apply_of_ne_of_ne b n]
    exact ⟨visits,fun v e => b (Goes.inp (other v e ▸ e) z)⟩
  rw [shift,dif_neg h,Equiv.refl_apply]
  exact ⟨visits,fun v e => h ⟨p,other v e ▸ e⟩⟩

theorem end_exists {D : Finset V} (L : Lane V i j) (a : Grow f D (blank G B) x) :
    ∃! p, EndAt L x p := by
  induction a with
  | start => exact ⟨i,initial _ _ _,fun _ b => b.unique (initial ..)⟩
  | @add z k _ _ can ih =>
    obtain ⟨p,b,_⟩ := ih
    have c := carried (f := f) (y := write f z k) ⟨can,rfl⟩ b
    exact ⟨_,c,fun _ d => d.unique c⟩

end ClockNetwork.Carrier
