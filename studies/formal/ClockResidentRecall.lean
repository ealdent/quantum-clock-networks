import Formal.ClockResidentCovers

/-! What the internal data license the resident to say. No actual
succession of configurations is a premise of the modal statements. -/
noncomputable section
namespace ClockNetwork.Resident
open StillGround
variable {I : Type}

/-- All worlds which could give this observer the very same report. -/
def fits (r : Report I) (w : World I) := see r.flag w = r

def certain (r : Report I) (i : I) (b : Bool) :=
  ∀ w, fits r w → w.source i = b

def openBit (r : Report I) (i : I) :=
  ∀ b : Bool, ∃ w, fits r w ∧ w.source i = b

def possibilities (r : Report I) (a : Cube I) : Set (Report I) :=
  {s | ∃ w, fits r w ∧ see a w = s}

theorem certain_when_lit (a : Cube I) (i : I) (h : a i = true) (w : World I) :
    certain (see a w) i (read (see a w) i) := by
  intro u hu
  change see a u = see a w at hu
  rw [← hu, decoded,h,Bool.true_and]

theorem single_recollection {a p : Cube I} (h : Recover p a) (w : World I) :
    possibilities (see a w) p = {restrictTo p (see a w)} := by
  classical
  have e := restore ((recover_iff p a).mp h) w
  ext r
  simp only [possibilities, Set.mem_setOf_eq, Set.mem_singleton_iff,e]
  obtain ⟨d,hd⟩ := h
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [← hd, ← hd w]
    exact congrArg d hv
  · rintro rfl
    exact ⟨w,rfl,rfl⟩

variable [DecidableEq I]

theorem open_when_dark {a : Cube I} {i : I} (e : a i = false) (w : World I) :
    openBit (see a w) i := by
  intro b
  by_cases h : w.source i = b
  · exact ⟨w,rfl,h⟩
  · refine ⟨twin i w,unseen e w,?_⟩
    simp only [twin, StillGround.flip, if_true]
    cases hw : w.source i <;> cases b <;> simp_all

theorem two_forecasts {a : Cube I} {i : I} (h : a i = false) (w : World I) :
    possibilities (see a w) (StillGround.flip i a) =
      {toggle i false (see a w), toggle i true (see a w)} ∧
    toggle i false (see a w) ≠ toggle i true (see a w) := by
  constructor
  · ext r
    constructor
    · rintro ⟨v,hv,rfl⟩
      change see a v = see a w at hv
      rw [← contact, hv]
      cases v.source i <;> simp
    · intro hr
      have t (b : Bool) : toggle i b (see a w) ∈ possibilities (see a w) (StillGround.flip i a) := by
        obtain ⟨v,hv,x⟩ := open_when_dark h w b
        refine ⟨v,hv,?_⟩
        change see a v = see a w at hv
        rw [← contact, hv, x]
      rcases Set.mem_insert_iff.mp hr with rfl|h'
      · exact t false
      · rw [Set.mem_singleton_iff.mp h']
        exact t true
  · intro he
    have t := congrArg (fun r => r.mark i) he
    simp [toggle] at t

end ClockNetwork.Resident
namespace ClockNetwork.Resident.Ring
open StillGround
variable {n : ℕ}

/-- A self-report calculated from the current cell and its neighbours.
The prior report can be reconstructed without querying the source or
reading an additional history register. -/
def recall (r : Report (Fin n)) (i : Fin n) : Report (Fin n) :=
  restrictTo (link i r.flag) r

theorem awareness [NeZero n] (h : 2 ≤ n) (a : Mask n) (ha : Good a) (e : bad a 0 = false)
    (w : World (Fin n)) :
    let r := see a w
    ∃! i, Less r.flag i ∧
      certain r i (read r i) ∧ openBit (recall r i) i ∧
      (∀ v, fits r v → see (link i r.flag) v = recall r i) := by
  obtain ⟨i,hi,ui⟩ := (identify h a ha e).1
  have d := (compare _ _).1.mp hi
  have dark : link i a i = false := by simp [link,d.1,d.2,StillGround.flip]
  have t : recall (see a w) i = see (link i a) w := (step_back h hi w).1
  refine ⟨i,⟨hi,certain_when_lit _ _ d.2 w,by rw [t]; exact open_when_dark dark w,?_⟩,
    fun j hj => ui j hj.1⟩
  intro v hv
  change see a v = see a w at hv
  change see (link i a) v = restrictTo (link i a) (see a w)
  rw [← hv,(step_back h hi v).1]

theorem anticipation [NeZero n] (h : 2 ≤ n) (a : Mask n) (ha : Good a) (e : bad a 0 = false)
    (w : World (Fin n)) :
    let r := see a w
    ∃! j, More r.flag j ∧ openBit r j ∧
      possibilities r (link j r.flag) = {toggle j false r, toggle j true r} ∧
      toggle j false r ≠ toggle j true r := by
  obtain ⟨j,hj,uj⟩ := (identify h a ha e).2
  obtain ⟨on,dark⟩ := (compare _ _).2.mp hj
  refine ⟨j,⟨hj,open_when_dark dark w,?_⟩,fun i hi => uj i hi.1⟩
  change possibilities (see a w) (link j a) = _ ∧ _
  rw [link,if_pos on]
  exact two_forecasts dark w

end ClockNetwork.Resident.Ring
