import Formal.ClockResidentIdentity

/-! For a fixed set of hidden data, does the apparent reconstruction
coincide with the report in the other configuration? Count exactly the
pairs that pass. This is distinct from having a reliable decoder. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ}

def Match (A : RecordRule n) (a : Mask n) (i : Fin n) (u : Data n) :=
  ∀ j, j ≠ i → A a u j = A (StillGround.flip i a) u j

instance matchDec (A : RecordRule n) (a : Mask n) (i : Fin n) (u : Data n) :
    Decidable (Match A a i u) := by unfold Match; infer_instance

theorem faithful (a : Mask n) (i : Fin n) (u : Data n) : Match plain a i u := by
  intro j e
  simp [plain,see,StillGround.flip,e]

theorem actual (s : Mask n → Mask n) (a : Mask n) (i : Fin n) (u : Data n) (h : a i = false) :
    Match (wired s) a i u ↔
      restrictTo a (book (wired s) (StillGround.flip i a) u) = book (wired s) a u := by
  constructor
  · intro hm
    refine Report.ext rfl rfl rfl ?_
    funext j
    cases e : a j with
    | false => simp [restrictTo,book,wired,plain,see,world,ink,e]
    | true =>
      have ne : j ≠ i := by intro he; subst j; simp [h] at e
      simp [restrictTo,book,e,hm j ne]
  · intro eq j e
    have v := congrFun (congrArg Report.mark eq) j
    cases d : a j with
    | false => simp [wired,plain,see,world,ink,d,StillGround.flip,e]
    | true => simpa [restrictTo,book,d] using v.symm

def Exposed (a : Mask n) (i j : Fin n) := NextTo i j ∧ a j = true

theorem collision (a : Mask n) (i : Fin n) (u : Data n) :
    Match rival a i u ↔ ∀ j, Exposed a i j → u.1.1 j = u.1.2 j := by
  have aux (j : Fin n) (e : j ≠ i) :
      rival a u j = rival (StillGround.flip i a) u j ↔
      (Exposed a i j → u.1.1 j = u.1.2 j) := by
    unfold Exposed
    rw [← switch_iff a i j]
    simp only [rival,wired,plain,world,see,swapLamps,ink]
    have t : StillGround.flip i a j = a j := by simp [StillGround.flip,e]
    rw [t]
    cases switchAt a j <;> cases switchAt (StillGround.flip i a) j <;> cases a j <;>
      simp [eq_comm]
  constructor
  · intro h j e
    have ne : j ≠ i := by
      intro k
      subst j
      have := e.1
      unfold NextTo at this
      omega
    exact (aux j ne).mp (h j ne) e
  · exact fun h j e => (aux j e).mpr (h j)

/-- Each edge has a canonical representation. Its two ends are the
stripes cut immediately on either side of cell i. The true arm puts
the lit side to the left, the false arm to the right. -/
def EmptySide (b : Bool) (i : Fin n) : Prop :=
  if b then i.val = 0 else i.val + 1 = n

instance emptySideDec (b : Bool) (i : Fin n) : Decidable (EmptySide b i) := by
  unfold EmptySide
  split <;> infer_instance

theorem exposed_iff (b : Bool) (i j : Fin n) :
    Exposed (stripe b i.val) i j ↔ if b then j.val + 1 = i.val else i.val + 1 = j.val := by
  cases b <;> simp only [Exposed, NextTo,stripe,Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false] <;>
    split_ifs <;> simp only [and_true,and_false] <;> grind

theorem none_exposed (b : Bool) (i : Fin n) (h : EmptySide b i) (j : Fin n) :
    ¬ Exposed (stripe b i.val) i j := by
  rw [exposed_iff]
  cases b <;> simp [EmptySide] at h ⊢ <;> omega

theorem one_exposed (b : Bool) (i : Fin n) (h : ¬ EmptySide b i) :
    ∃! j, Exposed (stripe b i.val) i j := by
  cases b with
  | true =>
    refine ⟨back i,?_,?_⟩
    · simp [EmptySide] at h
      simp [exposed_iff,back,h]
      omega
    · intro j hj
      simp [exposed_iff] at hj
      simp [Fin.ext_iff,back]
      split <;> omega
  | false =>
    refine ⟨ahead i,?_,?_⟩
    · simp [EmptySide] at h
      simp [exposed_iff,ahead,h]
    · intro j hj
      simp [exposed_iff] at hj
      simp [Fin.ext_iff,ahead]
      split <;> omega

theorem half_data (j : Fin n) :
    2 * (∑ u : Data n, if u.1.1 j = u.1.2 j then (1:ℝ) else 0) = Fintype.card (Data n) := by
  let p : Data n ≃ Data n := ⟨other false j,other false j,pair _ _,pair _ _⟩
  let f := fun u : Data n => if u.1.1 j = u.1.2 j then (1:ℝ) else 0
  have v (u : Data n) : f (p u) + f u = 1 := by
    simp only [p,f,Equiv.coe_fn_mk,other,change,StillGround.flip,if_true]
    cases u.1.1 j <;> cases u.1.2 j <;> simp
  change 2 * (∑ u, f u) = _
  rw [two_mul]
  calc
    _ = ∑ u, (f (p u) + f u) := by rw [sum_add_distrib,Equiv.sum_comp p f]
    _ = _ := by simp [v]

def overlap (A : RecordRule n) (b : Bool) (i : Fin n) :=
  ∑ u : Data n, if Match A (stripe b i.val) i u then (1:ℝ) else 0

theorem fixed_overlap (b : Bool) (i : Fin n) :
    overlap plain b i = Fintype.card (Data n) := by
  simp [overlap,faithful]

theorem wired_overlap (b : Bool) (i : Fin n) :
    2 * overlap rival b i = ((if EmptySide b i then 2 else 1) : ℝ) * Fintype.card (Data n) := by
  by_cases h : EmptySide b i
  · have H (u : Data n) : Match rival (stripe b i.val) i u :=
      (collision _ _ _).mpr fun j e => False.elim (none_exposed b i h j e)
    simp [overlap,H,h]
  · obtain ⟨j,hj,hu⟩ := one_exposed b i h
    have H (u : Data n) : Match rival (stripe b i.val) i u ↔ u.1.1 j = u.1.2 j := by
      rw [collision]
      exact ⟨fun g => g j hj, fun e k hk => by rwa [hu k hk]⟩
    simp only [overlap,H,h,if_false,one_mul]
    exact half_data j

end ClockNetwork.Resident.Ring
