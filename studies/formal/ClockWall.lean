import Formal.ClockSignal

/-!
Put a q-valued spin at every bond and favor adjacent colors increasing
by one. We index the bond before i by i. A failed step across site i is
a domain wall there. All spin configurations remain in the basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

abbrev Paint (n q : ℕ) := ZMod n → ZMod q

def broken (a : Paint n q) (i : ZMod n) := a (i+1) ≠ a i + 1

def walls (a : Paint n q) := univ.filter (broken a)

def texture (t : ZMod n) (c : ZMod q) : Paint n q :=
  fun i => c - pos i t

variable {t i : ZMod n} {a : Paint n q}

omit [Fact (2 < n)] in
theorem mem_walls : i ∈ walls a ↔ broken a i := by simp [walls]

omit [Fact (2 < n)] [NeZero n] in
theorem color (t : ZMod n) (c : ZMod q) : texture t c t = c := by
  simp [texture,here]

theorem step (c : ZMod q) (p : i ≠ t) : texture t c (i+1) = texture t c i + 1 := by
  rw [texture,texture,← succ_step (Ne.symm p),Nat.cast_add,Nat.cast_one]
  ring

theorem seam (t : ZMod n) (c : ZMod q) : broken (texture t c) t ↔ (n:ZMod q) ≠ 0 := by
  have k := pos_rev (next_ne t)
  rw [next_pos] at k
  rw [broken,color,texture,Ne,sub_eq_iff_eq_add,add_assoc,← Nat.cast_one (R:=ZMod q),
    ← Nat.cast_add,k]
  simp

theorem one (t : ZMod n) (c : ZMod q) (p : (n:ZMod q) ≠ 0) :
    walls (texture t c) = {t} := by
  ext i; rw [mem_walls,mem_singleton]
  by_cases h : i = t
  · subst i; exact iff_of_true ((seam ..).mpr p) rfl
  exact iff_of_false (not_not.mpr (step c h)) h

theorem uniform (t : ZMod n) (c : ZMod q) (p : (n:ZMod q) = 0) :
    walls (texture t c) = ∅ := by
  ext i; simp only [mem_walls,notMem_empty,iff_false]
  by_cases h : i = t
  · subst i; rw [seam]; simp [p]
  exact not_not.mpr (step c h)

theorem recover (a : Paint n q) (t : ZMod n) (p : ∀ i, i ≠ t → ¬broken a i) :
    a = texture t (a t) := by
  funext i
  induction i using (measure (fun j => pos j t)).wf.induction with
  | h i ih =>
    by_cases z : i = t
    · rw [z,color]
    have g := succ_step (Ne.symm z)
    have e := ih (i+1) (show pos (i+1) t < pos i t by omega)
    apply add_right_cancel (b := (1:ZMod q))
    rw [← step _ z,← e,not_not.mp (p i z)]

theorem unavoidable (p : (n:ZMod q) ≠ 0) (a : Paint n q) : (walls a).Nonempty := by
  by_contra h
  have e (i : ZMod n) : ¬broken a i := fun z => h ⟨i,mem_walls.mpr z⟩
  have m := recover a 0 (fun i _ => e i)
  exact e 0 (by rw [m,seam]; exact p)

omit [Fact (2 < n)] [NeZero n] in
theorem twist (size : 1 < q) (c : n.Coprime q) : (n:ZMod q) ≠ 0 :=
  fun e => (Nat.ne_of_gt size) (c.symm.eq_one_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp e))

omit [Fact (2 < n)] in
theorem both [NeZero q] (c : n.Coprime q) (t : ZMod n) (b : ZMod q) :
    ∃ k : ℕ, (k:ZMod n) = t ∧ (k:ZMod q) = b := by
  let a := (ZMod.chineseRemainder c).symm (t,b)
  have h := (ZMod.chineseRemainder c).apply_symm_apply (t,b)
  change ZMod.chineseRemainder c a = _ at h
  rw [← ZMod.natCast_zmod_val a,map_natCast] at h
  exact ⟨a.val,congrArg Prod.fst h,congrArg Prod.snd h⟩

end ClockNetwork.Wall
