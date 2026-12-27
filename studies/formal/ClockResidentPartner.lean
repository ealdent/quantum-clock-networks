import Formal.ClockResidentProbe

/-! Compute the two matrix elements in physical notebook coordinates.
On the subspace of valid rows, interference can occur only when the
marks away from the selected site agree for the same hidden assignment. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ}

def Dark (A : RecordRule n) := ∀ (a : Mask n) (u : Data n) (i : Fin n),
  a i = false → A a u i = (u.2.1 i ^^ u.2.2 i)

theorem plain_dark : Dark (plain (n := n)) := by
  intro a u i h
  simp [plain,see,world,ink,h]

theorem wired_dark (s : Mask n → Mask n) : Dark (wired s) := by
  intro a u i h
  exact plain_dark a (swapLamps (s a) u.1,u.2) i h

def Supported (A : RecordRule n) (f : Point n → ℂ) :=
  ∀ z, penalty (frame A z) ≠ 0 → f z = 0

theorem on_support (A : RecordRule n) (c : ℂ) : Supported A (ray A c) :=
  fun _ h => if_neg h

variable {A : RecordRule n} {f : Point n → ℂ}

theorem off_mark [NeZero n] (hf : Supported A f) (a : Mask n) (u : Data n) (d : Mask n)
    (h : d ≠ A a u) : f (a,u,d) = 0 :=
  hf _ fun e => h (((valid A a u d).mp e).2)

theorem other_end (a : Mask n) (i : Fin n) (u : Data n) :
    Match A (StillGround.flip i a) i u ↔ Match A a i u := by
  unfold Match
  simp only [flip_flip,eq_comm]

theorem mark_flip (d v : Mask n) (i : Fin n) (h : ∀ j, j ≠ i → d j = v j)
    (e : d i ≠ v i) : StillGround.flip i d = v := by
  funext j
  by_cases k : j = i
  · subst j
    simp only [StillGround.flip,if_true]
    cases t : d i <;> cases r : v i <;> simp_all
  · simp [StillGround.flip,k,h j k]

/-- Only the selected cell must have parity zero at its dark end. -/
def BlankAt (A : RecordRule n) (i : Fin n) :=
  ∀ (a : Mask n) (u : Data n), a i = false → A a u i = (u.2.1 i ^^ u.2.2 i)

/-- The negative entry of the Hadamard matrix never occurs on a
matching pair. One of the two flags is dark, forcing parity zero. -/
theorem no_minus (a : Mask n) (u : Data n) (i : Fin n) (ha : BlankAt A i)
    (h : A a u i = A (StillGround.flip i a) u i) :
    ((u.2.1 i ^^ u.2.2 i) ^^ A a u i) = false := by
  cases e : a i with
  | false => rw [ha _ _ e]; simp
  | true =>
    have b : StillGround.flip i a i = false := by simp [StillGround.flip,e]
    rw [h,ha _ _ b]
    simp

theorem paired_value [NeZero n] (hf : Supported A f) (s : Port n)
    (a : Mask n) (u : Data n) (i : Fin n) (hi : s.index a = i) (ha : BlankAt A i) :
    s.O f (a,u,A a u) = if Match A a i u
      then (q:ℂ) * f (StillGround.flip i a,u,A (StillGround.flip i a) u) else 0 := by
  simp only [Port.O,Port.target,Port.parity,hi,if_true,Bool.false_eq_true,if_false]
  by_cases h : Match A a i u
  · rw [if_pos h]
    by_cases e : A a u i = A (StillGround.flip i a) u i
    · have key : A a u = A (StillGround.flip i a) u := funext fun j => by
        by_cases k : j = i
        · rwa [k]
        · exact h j k
      have ne : StillGround.flip i (A a u) ≠ A (StillGround.flip i a) u := by
        intro g
        have d := congrFun g i
        simp [StillGround.flip,e] at d
      rw [off_mark hf _ _ _ ne,no_minus _ _ _ ha e,key]
      simp [sign]
    · rw [off_mark hf _ _ _ (fun g => e (congrFun g i)),mark_flip _ _ _ h e]
      simp
  · have ne : A a u ≠ A (StillGround.flip i a) u := fun g => h fun j _ => congrFun g j
    have neg : StillGround.flip i (A a u) ≠ A (StillGround.flip i a) u := by
      intro e
      apply h
      intro j hj
      simpa [StillGround.flip,hj] using congrFun e j
    rw [if_neg h,off_mark hf _ _ _ ne,off_mark hf _ _ _ neg]
    simp

/-- Summing any function that vanishes away from valid rows counts
each assignment and mask precisely once. -/
theorem sum_rows [NeZero n] {X : Type*} [AddCommMonoid X] (A : RecordRule n) (g : Point n → X)
    (h : ∀ z, penalty (frame A z) ≠ 0 → g z = 0) :
    (∑ z, g z) = ∑ v, g (row A v) := by
  classical
  rw [← sum_subset (subset_univ (univ.image (row A))) (by
    intro z _ he
    exact h z (fun hz => he (by simpa using (listed A z).mp hz))),sum_image (listed_once A).injOn]

theorem basis_zero (s : Port n) (z : Point n) :
    s.O (fun w => if w = z then 1 else 0) z = 0 := by
  have ne (x : Bool) : s.target x z ≠ z := by
    intro e
    have v := congrFun (congrArg Prod.fst e) (s.index z.1)
    simp [Port.target,StillGround.flip] at v
  simp [Port.O,ne]

end ClockNetwork.Resident.Ring
