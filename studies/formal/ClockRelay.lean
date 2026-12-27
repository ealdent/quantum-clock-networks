import Formal.ClockCount

/-!
A choice of one Boolean input per run. Only the table at i changes.
All other sites send the OR of the values they received, taking an
empty inbox to zero. This is the same test as on the unseeded network.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

omit [NeZero n] [Fact (2 < n)] in
section
variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

def relay (G : SimpleGraph V) (i : V) (b : Bool) : Policy G Bool :=
  fun k m => if k = i then b else decide (∃ j, m.val j = some true)

variable {i t k : V} {x : Word G Bool} {b : Bool}

theorem relay_value (v : Valid (relay G i b) t x) (a : x k ≠ none) :
    sent x k = some true ↔
      (k = i ∧ b = true) ∨ (k ≠ i ∧ ∃ j, sees x k j ∧ sent x j = some true) := by
  obtain ⟨⟨m,out⟩,e⟩ := Option.ne_none_iff_exists'.mp a
  have s : sent x k = some (relay G i b k m) := by
    rw [sent,e,v.honest.output k _ _ e]; rfl
  have r : (∃ j, sees x k j ∧ sent x j = some true) ↔ ∃ j, m.val j = some true := by
    have h (j) : slot x k j = m.val j := by rw [slot,e]; rfl
    constructor
    · rintro ⟨j,q,d⟩
      exact ⟨j,(h j).symm.trans ((v.honest.contents _ _ q).trans d)⟩
    rintro ⟨j,p⟩
    have u : sees x k j := by rw [sees,h,p]; simp
    exact ⟨j,u,(v.honest.contents _ _ u).symm.trans ((h j).trans p)⟩
  rw [s,r]
  by_cases n : k = i <;> simp [relay,n]

/-- An arm has no older input at its root and exactly the preceding
signal at each other site. Here rank measures position, not energy. -/
theorem arm_value (v : Valid (relay G i b) t x) (r : V → ℕ) (inj : Function.Injective r)
    (zero : r t = 0) (w : ℕ) (awake : ∀ k, r k ≤ w → x k ≠ none)
    (next : ∀ k, r k ≤ w → k ≠ t → ∃ j, sees x k j ∧ r j + 1 = r k)
    (small : r k ≤ w) :
    sent x k = some true ↔ b = true ∧ r i ≤ r k := by
  induction k using (measure r).wf.induction with
  | h k ih =>
    rw [relay_value v (awake k small)]
    by_cases p : k = i
    · subst k; simp
    rw [or_iff_right (fun a => p a.1),and_iff_right p]
    have neq : r i ≠ r k := fun h => p (inj h.symm)
    by_cases h : k = t
    · subst k
      rw [zero] at neq ⊢
      simp [sees,v.empty,neq]
    obtain ⟨j,a,e⟩ := next k small h
    have earlier : (∃ l, sees x k l ∧ sent x l = some true) ↔ sent x j = some true := by
      constructor
      · rintro ⟨l,r,s⟩; rw [v.single a r]; exact s
      exact fun z => ⟨_,a,z⟩
    rw [earlier,ih j (show r j < r k by omega) (by omega)]
    exact and_congr_right fun _ => by omega

end

variable {t i j : ZMod n} {b : Bool} {x : Word (graph n) Bool} {g : Gap n}

theorem observe_left (v : Valid (relay (graph n) i b) t x) (s : Same x (word t g))
    (m : pos t j ≤ lo g) :
    sent x j = some true ↔ b = true ∧ pos t i ≤ pos t j := by
  apply arm_value v _ (pos_inj t) (here t) (lo g) _ _ m
  · intro k h; exact (s.1 k).mpr ((word_active ..).mpr (Or.inl h))
  intro k h e
  exact ⟨k-1,(s.2 _ _).mpr ((word_sees ..).mpr ((arrow_prev ..).mpr
    ⟨pos_positive e.symm,h⟩)),pred_step e.symm⟩

theorem observe_right (v : Valid (relay (graph n) i b) t x) (s : Same x (word t g))
    (m : hi g < pos t j) :
    sent x j = some true ↔ b = true ∧ pos i t ≤ pos j t := by
  have nz : t ≠ j := fun e => by rw [e,here] at m; omega
  have p := pos_rev nz
  refine arm_value v _ (rev_inj t) (here t) (n-1-hi g) ?_ ?_ (by omega)
  · intro k a
    apply (s.1 k).mpr
    apply (word_active ..).mpr
    by_cases e : t = k
    · subst k; left; rw [here]; omega
    have h := pos_rev e
    right; omega
  intro k h e
  have a := pos_rev e.symm
  exact ⟨k+1,(s.2 _ _).mpr ((word_sees ..).mpr ((arrow_next ..).mpr (by omega))),succ_step e.symm⟩

omit [Fact (2 < n)] in
theorem no_wrap (t i j : ZMod n) :
    pos t i ≤ pos t j ↔ pos t i + pos i j = pos t j := by
  have a := pos_add t i j
  have l := pos_lt t i
  have r := pos_lt i j
  by_cases p : pos t i + pos i j < n
  · rw [Nat.mod_eq_of_lt p] at a; omega
  rw [Nat.mod_eq_sub_mod (not_lt.mp p),Nat.mod_eq_of_lt (by omega)] at a
  omega

omit [Fact (2 < n)] in
theorem no_wrap_rev (t i j : ZMod n) :
    pos i t ≤ pos j t ↔ pos i t + pos j i = pos j t := by
  have a := pos_add j i t
  have l := pos_lt i t
  have r := pos_lt j i
  by_cases p : pos j i + pos i t < n
  · rw [Nat.mod_eq_of_lt p] at a; omega
  rw [Nat.mod_eq_sub_mod (not_lt.mp p),Nat.mod_eq_of_lt (by omega)] at a
  omega

def direct (t : ZMod n) (g : Gap n) (i j : ZMod n) : Prop :=
  pos t i + pos i j ≤ lo g

def reverse (t : ZMod n) (g : Gap n) (i j : ZMod n) : Prop :=
  pos i t + pos j i + hi g < n

omit [Fact (2 < n)] in
theorem direct_iff (t : ZMod n) (g : Gap n) (i j : ZMod n) :
    direct t g i j ↔ pos t j ≤ lo g ∧ pos t i ≤ pos t j := by
  unfold direct
  have k := margins g
  constructor
  · intro h
    have e := pos_add t i j
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  rintro ⟨a,c⟩; rw [(no_wrap ..).mp c]; exact a

omit [Fact (2 < n)] in
theorem reverse_iff (t : ZMod n) (g : Gap n) (e : i ≠ j) :
    reverse t g i j ↔ hi g < pos t j ∧ pos i t ≤ pos j t := by
  unfold reverse
  constructor
  · intro h
    have a := pos_add j i t
    rw [Nat.mod_eq_of_lt (by omega)] at a
    have k := pos_positive e.symm
    have b : t ≠ j := by rintro rfl; rw [here] at a; omega
    have r := pos_rev b
    omega
  rintro ⟨a,c⟩
  have b : t ≠ j := by rintro rfl; rw [here] at a; omega
  have k := pos_rev b
  rw [(no_wrap_rev ..).mp c]; omega

omit [Fact (2 < n)] in
theorem exclusive (e : i ≠ j) (h : direct t g i j) (k : reverse t g i j) : False :=
  (not_lt_of_ge ((direct_iff ..).mp h).1) ((margins g).1.trans ((reverse_iff _ _ e).mp k).1)

theorem receipt_iff (v : Valid (relay (graph n) i b) t x) (s : Same x (word t g)) (e : i ≠ j) :
    sent x j = some true ↔ b = true ∧ (direct t g i j ∨ reverse t g i j) := by
  rw [direct_iff,reverse_iff _ _ e]
  have l := margins g
  by_cases a : pos t j ≤ lo g
  · rw [observe_left v s a]; simp [a,show ¬hi g < pos t j by omega]
  by_cases c : hi g < pos t j
  · rw [observe_right v s c]; simp [a,c]
  have z : x j = none := by
    by_contra k
    exact ((word_active ..).mp ((s.1 _).mp k)).elim a c
  simp [sent,z,a,c]

def outputs (j : ZMod n) (x : State (graph n) Bool) : Prop := sent x.2 j = some true

theorem answered (e : i ≠ j) (t : ZMod n) (g : Gap n) (b : Bool) :
    outputs j (answer (track n) (relay (graph n) i b) (choose t (some g))).val ↔
      b = true ∧ (direct t g i j ∨ reverse t g i j) := by
  let f := relay (graph n) i b
  let z := choose t (some g)
  exact receipt_iff (answer (track n) f z).property (decode_shape f (diagram (track n) z)) e

theorem answered_blank (t i j : ZMod n) (b : Bool) :
    ¬outputs j (answer (track n) (relay (graph n) i b) (choose t none)).val := by
  let f := relay (graph n) i b
  let z := choose t none
  have h := (decode_shape f (diagram (track n) z)).1 j
  have a : decode f (diagram (track n) z) j = none := by
    by_contra k; exact h.mp k rfl
  change ¬sent (decode f (diagram (track n) z)) j = some true
  simp [sent,a]

end ClockNetwork.Circle
