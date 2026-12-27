import Formal.ClockArms

/-!
The two endpoints of the vacant interval determine the pattern.
No multiplicity is assigned to the possible interleavings of writes.
The count is over distinct product states, as required by the Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

omit [NeZero n] [Fact (2 < n)] in
theorem unit_word_ext {V : Type} {G : SimpleGraph V} {x y : Tags G} (h : Same x y) : x = y := by
  funext i
  by_cases e : x i ≠ none
  · obtain ⟨⟨m,⟨⟩⟩,a⟩ := Option.ne_none_iff_exists'.mp e
    obtain ⟨⟨u,⟨⟩⟩,b⟩ := Option.ne_none_iff_exists'.mp ((h.1 _).mp e)
    have k : m = u := by
      apply Subtype.ext
      funext j
      have q := h.2 i j
      rw [sees,sees,slot,slot,a,b] at q
      change m.val j ≠ none ↔ u.val j ≠ none at q
      cases hm : m.val j <;> cases hu : u.val j <;> simp [hm,hu] at q ⊢
    rw [a,b,k]
  exact (not_not.mp e).trans (not_not.mp (mt (h.1 i).mpr e)).symm

theorem word_ne_blank (t : ZMod n) (g : Gap n) : word t g ≠ blank (graph n) Unit := by
  intro e
  have z := (word_active t g t).mpr (Or.inl (by rw [here]; omega))
  rw [e] at z; exact z rfl

theorem covers {t : ZMod n} {g k : Gap n} (h : word t g = word t k) :
    lo k ≤ lo g ∧ hi g ≤ hi k := by
  obtain ⟨lt,hg⟩ := margins g
  have inside (i : ℕ) (a : lo g < i) (b : i ≤ hi g) : lo k < i ∧ i ≤ hi k := by
    have eq := pos_reach t (b.trans_lt hg)
    have no : ¬openAt t g (t+i) := by unfold openAt; rw [eq]; omega
    have e := mt (word_active t g _).mp no
    rw [h,word_active] at e
    unfold openAt at e; rw [eq] at e; omega
  have l := inside (lo g+1) (Nat.lt_succ_self _) lt
  have u := inside (hi g) lt le_rfl
  omega

theorem word_inj (t : ZMod n) : Function.Injective (word t) := by
  rintro ⟨b,a⟩ ⟨d,c⟩ e
  obtain ⟨u,v⟩ := covers e
  obtain ⟨p,q⟩ := covers e.symm
  have bd : b = d := Fin.ext (Nat.le_antisymm v q)
  subst d
  have ac : a = c := Fin.ext (Nat.le_antisymm p u)
  subst c; rfl

theorem choose_inj (t : ZMod n) : Function.Injective (choose t) := by
  intro a b h
  have e := congrArg (fun z : Pattern (graph n) => z.val.2) h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some k => exact (word_ne_blank _ _ e.symm).elim
  | some g =>
    cases b with
    | none => exact (word_ne_blank _ _ e).elim
    | some k => exact congrArg some (word_inj t e)

theorem location (t : ZMod n) (g : Option (Gap n)) : (choose t g).val.1 = t := by cases g <;> rfl

def pictures (n : ℕ) [NeZero n] [Fact (2 < n)] :
    (ZMod n × Option (Gap n)) ≃ Pattern (graph n) :=
  Equiv.ofBijective (fun p => choose p.1 p.2) (by
    constructor
    · rintro ⟨t,g⟩ ⟨u,k⟩ h
      change choose t g = choose u k at h
      have z := congrArg (fun a : Pattern (graph n) => a.val.1) h
      dsimp only at z
      rw [location,location] at z
      subst u; rw [choose_inj t h]
    rintro ⟨⟨t,x⟩,v⟩
    change Valid (fixed (graph n)) t x at v
    by_cases on : x t ≠ none
    · obtain ⟨g,a⟩ := interval v on
      have same : Same x (word t g) :=
        ⟨fun i => (a i).trans (word_active ..).symm,
          fun i j => (canonical v a i j).trans (word_sees ..).symm⟩
      refine ⟨(t,some g),Subtype.ext ?_⟩
      exact Prod.ext (show t=t from rfl) (unit_word_ext same).symm
    have z := v.unbound (track n) (not_not.mp on)
    refine ⟨(t,none),Subtype.ext ?_⟩
    exact Prod.ext (show t=t from rfl) z.symm)

def casesCount (n : ℕ) := n * (n.choose 2 + 1)

omit [NeZero n] [Fact (2 < n)] in
theorem gap_count (n : ℕ) : Fintype.card (Gap n) = n.choose 2 := by
  simp only [Gap,Fintype.card_sigma,Fintype.card_fin,Nat.choose_two_right]
  exact (Fin.sum_univ_eq_sum_range id n).trans (Finset.sum_range_id _)

omit [NeZero n] [Fact (2 < n)] in
theorem count_via {V B X : Type} {G : SimpleGraph V} [DecidableEq V]
    [Fintype V] [Fintype B] [Fintype X] (f : Policy G B) (e : X ≃ Good f) :
    count f = Fintype.card X :=
  (Fintype.card_congr e).symm

theorem pattern_count (n : ℕ) [NeZero n] [Fact (2 < n)] :
    count (fixed (graph n)) = casesCount n := by
  rw [count_via _ (pictures n),Fintype.card_prod,ZMod.card,Fintype.card_option,gap_count]
  rfl

theorem state_count {B : Type} [Fintype B] (f : Policy (graph n) B) :
    count f = casesCount n := (count_independent (track n) f).trans (pattern_count n)

end ClockNetwork.Circle
