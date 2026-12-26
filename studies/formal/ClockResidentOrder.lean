import Formal.ClockResidentBranch
import Formal.ClockResidentLinks

/-! Inference of the two distinct neighbours from the bank's own data.
Only the names of the two ends of a contact are used. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset

variable {n : ℕ}
abbrev Legal (n : ℕ) := {a : Mask n // Good a}

def chart (p : Bool × Fin n) : Legal n :=
  ⟨stripe p.1 p.2.val, by rw [Good, sole p.1 p.2, card_singleton]⟩

def coords [NeZero n] : (Bool × Fin n) ≃ Legal n :=
  Equiv.ofBijective chart (by
    constructor
    · rintro ⟨b,k⟩ ⟨c,l⟩ e
      obtain ⟨rfl,rfl⟩ := unique_coords b c k l (congrArg Subtype.val e)
      rfl
    · rintro ⟨a,ha⟩
      obtain ⟨k,hk⟩ := card_eq_one.mp ha
      obtain ⟨b,hb⟩ := shape hk
      exact ⟨(b,k),Subtype.ext hb.symm⟩)

instance legalFinite [NeZero n] : Fintype (Legal n) :=
  Fintype.ofEquiv _ coords

theorem count [NeZero n] : Fintype.card (Legal n) = 2*n := by
  simpa using Fintype.card_congr (coords (n := n)).symm

/-- Exactly two masks have their only fault on the marked bond.
They have either no readable lamps or all lamps readable. -/
theorem extremes [NeZero n] :
    (∑ v : Legal n, if bad v.val 0 then 1 else 0 : ℕ) = 2 := by
  rw [← Equiv.sum_comp coords (fun v => if bad v.val 0 then (1:ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  have one (b : Bool) (k : Fin n) : bad (coords (b,k)).val 0 = true ↔ (0:Fin n) = k :=
    locate b k 0
  simp [one]

def Less (a : Mask n) (i : Fin n) :=
  Recover (link i a) a ∧ ¬ Recover a (link i a)

def More (a : Mask n) (i : Fin n) :=
  Recover a (link i a) ∧ ¬ Recover (link i a) a

theorem compare (a : Mask n) (i : Fin n) :
    (Less a i ↔ gate a i = true ∧ a i = true) ∧
    (More a i ↔ gate a i = true ∧ a i = false) := by
  cases e : gate a i with
  | false => simp [Less,More,link,e]
  | true =>
    cases b : a i with
    | false =>
      obtain ⟨x,y,_⟩ := one_more b
      simp [Less, More, link, e, x, y]
    | true =>
      have t : StillGround.flip i a i = false := by simp [StillGround.flip,b]
      obtain ⟨x,y,_⟩ := one_more t
      simp only [flip_flip] at x y
      simp [Less, More, link, e, x, y]

theorem two_sides (h : 2 ≤ n) (b : Bool) (k : Fin n) (hk : 0 < k.val) (i : Fin n) :
    (gate (stripe b k.val) i = true ∧ stripe b k.val i = b ↔ i = back k) ∧
    (gate (stripe b k.val) i = true ∧ stripe b k.val i = !b ↔ i = k) := by
  have e : stripe b k.val (back k) = b := by
    simp only [stripe, back, if_neg hk.ne']
    rw [if_pos (by omega)]
  have t : stripe b k.val k = !b := by simp [stripe]
  have d := (sep h k).1
  rw [gate_iff h (sole b k)]
  by_cases f : i = k
  · subst i
    cases b <;> simp [t, Ne.symm d]
  by_cases g : i = back k
  · subst i
    cases b <;> simp [e, d]
  · simp [f,g]

/-- The resident finds its less informative neighbour and its more
informative neighbour without being given a direction along the ring. -/
theorem identify [NeZero n] (h : 2 ≤ n) (a : Mask n) (ha : Good a)
    (inside : bad a 0 = false) : (∃! i, Less a i) ∧ ∃! j, More a j := by
  obtain ⟨k,hk⟩ := card_eq_one.mp ha
  obtain ⟨b,rfl⟩ := shape hk
  have pos : 0 < k.val := by
    by_contra! he
    have t := (locate b k 0).mpr (Fin.ext (by simp; omega))
    simp [inside] at t
  have q := two_sides h b k pos
  simp_rw [(compare _ _).1, (compare _ _).2]
  cases b
  · exact ⟨⟨k,(q k).2.mpr rfl,fun j => (q j).2.mp⟩,
      ⟨back k,(q _).1.mpr rfl,fun j => (q j).1.mp⟩⟩
  · exact ⟨⟨back k,(q _).1.mpr rfl,fun j => (q j).1.mp⟩,
      ⟨k,(q k).2.mpr rfl,fun j => (q j).2.mp⟩⟩

theorem endpoints [NeZero n] (h : 2 ≤ n) (b : Bool) (i : Fin n) :
    (Less (fun _ => b) i ↔ (i = 0 ∨ i = back 0) ∧ b = true) ∧
    (More (fun _ => b) i ↔ (i = 0 ∨ i = back 0) ∧ b = false) := by
  have hs : (fun _ : Fin n => b) = stripe (!b) 0 := by funext j; simp [stripe]
  have t : faults (fun _ : Fin n => b) = {0} := by rw [hs]; exact sole (!b) 0
  rw [(compare _ _).1, (compare _ _).2, gate_iff h t]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem step_back (h : 2 ≤ n) {a : Mask n} {i : Fin n} (p : Less a i) (w : World (Fin n)) :
    restrictTo (link i a) (see a w) = see (link i a) w ∧
    More (link i a) i ∧
    see (link i a) (twin i w) = see (link i a) w ∧ read (see a w) i = w.source i := by
  obtain ⟨e,b⟩ := (compare a i).1.mp p
  have f : link i a i = false := by simp [link,e,StillGround.flip,b]
  refine ⟨restore ((recover_iff _ _).mp p.1) _,?_, unseen f w, by simp [b]⟩
  rwa [More,reverse h]

/-- No order of contacts is used in the hypothesis. It suffices to
look for the neighbouring cell that separates fewer source words. -/
theorem missing {a : Mask n} {i : Fin n} (p : More a i) (w : World (Fin n)) :
    see a (twin i w) = see a w ∧
    see (link i a) (twin i w) ≠ see (link i a) w ∧
    see (link i a) w = toggle i (w.source i) (see a w) := by
  obtain ⟨e,b⟩ := (compare a i).2.mp p
  refine ⟨unseen b _, ?_, by rw [link,if_pos e,contact]⟩
  intro eq
  have t := congrArg (fun r => read r i) eq
  simp [link,e,b,twin,StillGround.flip] at t

end ClockNetwork.Resident.Ring
