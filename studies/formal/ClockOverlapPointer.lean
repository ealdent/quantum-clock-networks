import Formal.ClockOverlapCalibration

/-! No assigned position for the observer is needed. Each cell has a
possible pointer. Only a failed bond compares its spin with its pointer.
All other couplings between pointers will be nearest-neighbour equalities. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident
open Resident.Ring (Mask bad)
variable {n : ℕ} [NeZero n]

def disagree (i : Fin n) (b : Bool) (f : State n) (x : Raw n) :=
  if bad x.1 i then (if b then f x - sense i f x else sense i f x) else 0

def probe (z : Mask n) (f : State n) := ∑ i, Law.mass (disagree i (z i) f)
def blank (b : Bool) : Mask n := fun _ => b

omit [NeZero n] in
theorem probe_nn (z : Mask n) (f : State n) : 0 ≤ probe z f :=
  sum_nonneg fun _ _ => Law.positive_mass _

omit [NeZero n] in
theorem sum_at (i : Fin n) (b : Bool) (f : State n) :
    disagree i b (disagree i b f) = disagree i b f := by
  funext x
  have t : bad (invert i x).1 i = bad x.1 i := rfl
  simp only [disagree,sense,t,back_spin i x]
  split <;> cases b <;> simp <;> ring

theorem at_port (b : Bool) (f : State n) (v : Position n) :
    (∑ i, Complex.normSq (disagree i b f (embed v))) =
    Complex.normSq ((if b then minus (restrict f) else plus (restrict f)) v) := by
  rw [sum_eq_single (site v.1)]
  · rw [disagree,show (embed v).1 = v.1.val from rfl,if_pos ((localize v.1 _).mpr rfl),at_spin,if_pos rfl]
    cases b <;> rfl
  · intro i _ ne
    rw [disagree,show (embed v).1 = v.1.val from rfl,if_neg (fun t => ne ((localize v.1 i).mp t))]
    simp
  · simp

theorem price_on_words (b : Bool) (f : State n) :
    Law.mass (if b then minus (restrict f) else plus (restrict f)) ≤ probe (blank b) f := by
  classical
  simp only [Law.mass,probe,blank]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  simp_rw [← at_port]
  rw [← sum_image distinct.injOn (f := fun x => ∑ i, Complex.normSq (disagree i b f x))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem probe_clean (b : Bool) (f : State n) (cleanWave : extras f = 0) :
    probe (blank b) f = Law.mass (if b then minus (restrict f) else plus (restrict f)) := by
  have outside (x : Raw n) (t : penalty x ≠ 0) : f x = 0 := by
    have eq := congrFun cleanWave x
    simpa [extras,t] using eq
  have vanish (x : Raw n) (t : penalty x ≠ 0) :
      (∑ i, Complex.normSq (disagree i b f x)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases u : bad x.1 i = true
    · have w : penalty (invert i x) ≠ 0 := fun r =>
        t (by simpa only [back_spin i x] using valid_spin (invert i x) i u r)
      simp [disagree,sense,u,outside x t,outside _ w]
    · simp [disagree,u]
  simp only [Law.mass,probe,blank]
  rw [sum_comm,sum_valid _ vanish]
  simp_rw [at_port]

theorem detects (q : Mask n) (b : Bool) (ne : b ≠ obstructed (test q)) (f : State n) :
    Law.mass f ≤ loss q f + probe (blank b) f := by
  have k := price_on_words b f
  rw [mass_split f,exhaustive (restrict f),loss,wrong]
  cases b <;> cases t : obstructed (test q) <;> simp [t] at ne k ⊢ <;> linarith

end ClockNetwork.Overlap.Book
