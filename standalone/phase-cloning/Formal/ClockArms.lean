import Formal.ClockWindow

/-!
Conversely, every valid nonblank record has a single dormant interval.
A citation to the preceding site forces all earlier sites on that arm
to be occupied, and similarly for a citation to the following site.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} {f : Policy (graph n) B} {t i j : ZMod n} {x : Word (graph n) B}

theorem vacancy (h : Valid f t x) : ∃ k, x k = none := by
  by_contra! all
  obtain ⟨k,_,p⟩ := h.noLoop (track n) univ (fun i _ => mem_active.mpr (all i)) univ_nonempty
  have both (v : ZMod n) (a : (graph n).Adj k v) : sees x k v :=
    (h.honest.pair k v a (all k) (all v)).mpr (fun s => s (p v (mem_univ _)))
  exact diff k (h.single (both _ (Or.inl rfl)) (both _ (Or.inr rfl)))

theorem back_left (h : Valid f t x) (p : sees x i (i-1)) (e : i-1 ≠ t) :
    sees x (i-1) (i-1-1) := by
  obtain ⟨k,a,_⟩ := h.parent e (h.honest.cites p)
  have edge := sees_adj a
  rcases edge with rfl|rfl
  · exact a
  rw [sub_add_cancel] at a
  exact ((h.honest.pair i _ (Or.inl rfl) (sees_active p) (h.honest.cites p)).mp p a).elim

theorem back_right (h : Valid f t x) (p : sees x i (i+1)) (e : i+1 ≠ t) :
    sees x (i+1) (i+1+1) := by
  obtain ⟨k,a,_⟩ := h.parent e (h.honest.cites p)
  have edge := sees_adj a
  rcases edge with rfl|rfl
  · rw [add_sub_cancel_right] at a
    exact ((h.honest.pair i _ (Or.inr rfl) (sees_active p) (h.honest.cites p)).mp p a).elim
  exact a

omit [Fact (2 < n)] in
theorem rev_inj (t : ZMod n) : Function.Injective (fun i => pos i t) := by
  intro i j e; exact sub_right_inj.mp (ZMod.val_injective _ e)

theorem left_arm (h : Valid f t x) (p : sees x i (i-1)) (k : pos t j ≤ pos t i) : x j ≠ none := by
  induction i using (measure (pos t)).wf.induction with
  | h i ih =>
    have n : t ≠ i := by rintro rfl; exact p (h.empty _)
    rcases k.eq_or_lt with a|a
    · rw [pos_inj t a]; exact sees_active p
    have step := pred_step n
    have b : pos t j ≤ pos t (i-1) := by omega
    rcases b.eq_or_lt with z|z
    · rw [pos_inj t z]; exact h.honest.cites p
    have e : i-1 ≠ t := by intro e; rw [e,here] at z; omega
    exact ih (i-1) (show pos t (i-1) < pos t i by omega) (back_left h p e) b

theorem right_arm (h : Valid f t x) (p : sees x i (i+1)) (k : pos j t ≤ pos i t) : x j ≠ none := by
  induction i using (measure (fun k => pos k t)).wf.induction with
  | h i ih =>
    have n : t ≠ i := by rintro rfl; exact p (h.empty _)
    rcases k.eq_or_lt with a|a
    · rw [rev_inj t a]; exact sees_active p
    have step := succ_step n
    have b : pos j t ≤ pos (i+1) t := by omega
    rcases b.eq_or_lt with z|z
    · rw [rev_inj t z]; exact h.honest.cites p
    have e : i+1 ≠ t := by intro e; rw [e,here] at z; omega
    exact ih (i+1) (show pos (i+1) t < pos i t by omega) (back_right h p e) b

theorem interval (h : Valid f t x) (on : x t ≠ none) :
    ∃ g : Gap n, ∀ i, x i ≠ none ↔ openAt t g i := by
  let s := univ.filter fun k => x k = none
  have ne : s.Nonempty := by
    obtain ⟨k,p⟩ := vacancy h
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  obtain ⟨a,ha,amin⟩ := exists_min_image s (pos t) ne
  obtain ⟨b,hb,bmax⟩ := exists_max_image s (pos t) ne
  have va := (mem_filter.mp ha).2
  have vb := (mem_filter.mp hb).2
  have ea : t ≠ a := by rintro rfl; contradiction
  have eb : t ≠ b := by rintro rfl; contradiction
  have lt := pos_positive ea
  have ab := amin b hb
  let g : Gap n := ⟨⟨pos t b,pos_lt ..⟩,⟨pos t a-1,show pos t a-1 < pos t b by omega⟩⟩
  refine ⟨g,fun i => ?_⟩
  change x i ≠ none ↔ pos t i ≤ pos t a - 1 ∨ pos t b < pos t i
  constructor
  · intro k
    by_cases e : i = t
    · subst i; left; rw [here]; omega
    obtain ⟨u,w,_⟩ := h.parent e k
    rcases sees_adj w with rfl|rfl
    · have no : ¬pos t a ≤ pos t i := fun le => left_arm h w le va
      left; omega
    have no : ¬pos b t ≤ pos i t := fun le => right_arm h w le vb
    have s1 := pos_rev eb
    have s2 := pos_rev (Ne.symm e)
    right; omega
  intro hit n
  have m : i ∈ s := mem_filter.mpr ⟨mem_univ _,n⟩
  have l := amin i m
  have u := bmax i m
  omega

theorem canonical {g : Gap n} (h : Valid f t x) (eq : ∀ i, x i ≠ none ↔ openAt t g i) :
    ∀ i j, sees x i j ↔ arrow t g i j := by
  have one (u v : ZMod n) (w : sees x u v) : arrow t g u v := by
    have ne : t ≠ u := by rintro rfl; exact w (h.empty _)
    have a := (eq u).mp (sees_active w)
    obtain ⟨ab,bn⟩ := margins g
    rcases sees_adj w with rfl|rfl
    · rw [arrow_prev]
      refine ⟨pos_positive ne,?_⟩
      by_contra l
      have k := a.resolve_left l
      let j := t + ((hi g : ℕ) : ZMod n)
      have r : pos t j = hi g := pos_reach _ bn
      have seen := left_arm h w (j := j) (by omega)
      have m := (eq j).mp seen
      unfold openAt at m; omega
    rw [arrow_next]
    by_contra l
    have k := a.resolve_right l
    let j := t + ((hi g : ℕ) : ZMod n)
    have r : pos t j = hi g := pos_reach _ bn
    have z : t ≠ j := by rintro e; rw [← e,here] at r; omega
    have s1 := pos_rev z
    have s2 := pos_rev ne
    have seen := right_arm h w (j := j) (by omega)
    have m := (eq j).mp seen
    unfold openAt at m; omega
  intro u v
  refine ⟨one u v, fun a => ?_⟩
  have l := (eq _).mpr (arrow_on a)
  have r := (eq _).mpr (arrow_parent a)
  exact (h.honest.pair u v (adjacent a) l r).mpr fun bad =>
    (arrow_pair (arrow_on a) (arrow_parent a) (adjacent a)).mp a (one v u bad)

end ClockNetwork.Circle
