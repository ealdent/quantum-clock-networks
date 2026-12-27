import Formal.ClockBoundary
import Formal.ClockTally

/-!
The two readings are observable distances to the two hands. Prove
that they give the actual lengths of the two recorded paths, for
arbitrary local messages and for all possible particle sites.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Carrier Relation

variable {B : Type} {x : Word (graph n) B} {g : Gap n} {t k : ZMod n}

theorem steps_up (s : Same x (word t g)) (h : pos t k ≤ lo g) :
    ReflTransGen (Goes (path true t) x) t k := by
  induction k using (measure (pos t)).wf.induction with
  | h k ih =>
    by_cases e : t = k
    · subst k; exact .refl
    have m := pred_step e
    have v : Goes (path true t) x (k-1) k := by
      refine ⟨⟨rfl,Ne.symm e⟩,(s.2 _ _).mpr ?_⟩
      rw [word_sees,arrow_prev]; exact ⟨pos_positive e,h⟩
    exact (ih _ (show pos t (k-1) < pos t k by omega) (by omega)).tail v

theorem steps_down (s : Same x (word t g)) (h : pos k t ≤ n-1-hi g) :
    ReflTransGen (Goes (path false t) x) t k := by
  induction k using (measure (fun y => pos y t)).wf.induction with
  | h k ih =>
    by_cases e : t = k
    · subst k; exact .refl
    have m := succ_step e
    have q := pos_rev e
    have v : Goes (path false t) x (k+1) k := by
      refine ⟨⟨rfl,Ne.symm e⟩,(s.2 _ _).mpr ?_⟩
      rw [word_sees,arrow_next]; omega
    exact (ih _ (show pos (k+1) t < pos k t by omega) (by omega)).tail v

theorem up_tip (s : Same x (word t g)) (a : EndAt (path true t) x k) :
    pos t k = lo g := by
  let u : ZMod n := t + lo g
  have m := margins g
  have e : pos t u = lo g := pos_reach _ (by omega)
  have b : EndAt (path true t) x u := by
    refine ⟨steps_up s e.le, fun j r => ?_⟩
    have d : u = j-1 := r.1.1
    have c := pred_step (Ne.symm r.1.2)
    have z := (s.2 _ _).mp r.2
    rw [d,word_sees,arrow_prev] at z
    rw [← d] at c
    omega
  rw [a.unique b,e]

theorem down_tip (s : Same x (word t g)) (a : EndAt (path false t) x k) :
    pos k t = n-1-hi g := by
  let u : ZMod n := t - ((n-1-hi g : ℕ) : ZMod n)
  have m := margins g
  have e : pos u t = n-1-hi g := by
    unfold u pos; rw [sub_sub_cancel,ZMod.val_natCast_of_lt (by omega)]
  have b : EndAt (path false t) x u := by
    refine ⟨steps_down s e.le, fun j r => ?_⟩
    have d : u = j+1 := r.1.1
    have c := succ_step (Ne.symm r.1.2)
    have q := pos_rev (Ne.symm r.1.2)
    have z := (s.2 _ _).mp r.2
    rw [d,word_sees,arrow_next] at z
    rw [← d] at c
    omega
  rw [a.unique b,e]

variable (f : Policy (graph n) B)

def positions (a : Good f) : Places n :=
  fun b => (end_exists (path b a.val.1) (a.property.built (track n))).exists.choose

def put : Good f ↪ Base n B where
  toFun a := (a.val,positions f a)
  inj' := fun _ _ e => Subtype.ext (congrArg Prod.fst e)

theorem placed (a : Good f) : ValidAt f (put f a) :=
  ⟨a.property,fun b => (end_exists (path b a.val.1)
    (a.property.built (track n))).exists.choose_spec⟩

theorem valid_range (z : Base n B) : z ∈ Set.range (put f) ↔ ValidAt f z := by
  constructor
  · rintro ⟨a,rfl⟩; exact placed ..
  intro v
  let a : Good f := ⟨z.1,v.1⟩
  exact ⟨a,Prod.ext rfl (unique_tips (placed f a).2 v.2)⟩

def branch (t : ZMod n) (u : Option (Gap n)) :=
  put f (answer (track n) f (choose t u))

theorem lengths (t : ZMod n) (g : Gap n) :
    reading (branch f t (some g)) true = lo g ∧
    reading (branch f t (some g)) false = n-1-hi g := by
  let a := answer (track n) f (choose t (some g))
  have s : Same a.val.2 (word t g) := decode_shape f (diagram (track n) (choose t (some g)))
  exact ⟨up_tip s ((placed f a).2 true),down_tip s ((placed f a).2 false)⟩

theorem no_ticks (t : ZMod n) (d : Bool) : reading (branch f t none) d = 0 := by
  let a := answer (track n) f (choose t none)
  have v := (placed f a).2 d
  have s : Same a.val.2 (blank (graph n) Unit) := decode_shape f (diagram (track n) (choose t none))
  have e : a.val.2 = blank (graph n) B := funext fun i =>
    not_not.mp (mt (s.1 i).mp (fun h => h rfl))
  change EndAt (path d t) a.val.2 (positions f a d) at v
  rw [e] at v
  change ticks d t (positions f a d) = 0
  rw [v.unique (initial ..),ticks_self]

end ClockNetwork.Hands
