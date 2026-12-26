import Formal.ClockResidentWiring

/-! Exact criterion for retention when each answer may refer to one
of two sources. Rewiring an old bit makes its earlier answer as hard to
predict from the richer-looking report as a fresh fair coin. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ} (s : Mask n → Mask n) (a b : Mask n) (j : Fin n)

def other (t : Bool) (i : Fin n) := change i (false,t)

theorem pair (t : Bool) (i : Fin n) : Function.Involutive (other t i) := by
  intro u
  cases t <;> simp [other,change]

theorem decode_wire (u : Data n) :
    read (book (wired s) a u) j = (a j && (swapLamps (s a) u.1).1 j) :=
  decoded a (world (swapLamps (s a) u.1,u.2)) j

theorem opposite (h : a j = true) (u : Data n) :
    read (book (wired s) a (other (s a j) j u)) j = !read (book (wired s) a u) j := by
  rw [decode_wire,decode_wire]
  cases e : s a j <;> simp [other,change,swapLamps,e,StillGround.flip,h]

theorem indistinct (h : b j = false ∨ s a j ≠ s b j) (u : Data n) :
    book (wired s) b (other (s a j) j u) = book (wired s) b u := by
  refine Report.ext rfl ?_ ?_ ?_
  · cases s a j <;> simp [book,other,change]
  · cases s a j <;> simp [book,other,change]
  funext i
  by_cases e : i = j
  · subst i
    cases p : s a j <;> cases q : s b j <;>
      simp [book,wired,plain,see,ink,swapLamps,world,other,change,p,q] at h ⊢ <;> simp [h]
  · cases p : s a j <;>
      simp [book,wired,plain,see,swapLamps,world,other,change,StillGround.flip,e]

/-- Include every selection and predictor based on the whole apparent
successor. Any retained subpopulation still has success rate one half. -/
theorem coin (h : a j = true) (gone : b j = false ∨ s a j ≠ s b j)
    (keep guess : Report (Fin n) → Bool) :
    (∑ u : Data n, if keep (book (wired s) b u) &&
      (guess (book (wired s) b u) == read (book (wired s) a u) j) then 1 else 0 : ℕ) =
    ∑ u : Data n, if keep (book (wired s) b u) &&
      (guess (book (wired s) b u) != read (book (wired s) a u) j) then 1 else 0 := by
  let f := other (s a j) j
  let e : Data n ≃ Data n := ⟨f,f,pair _ _,pair _ _⟩
  rw [← Equiv.sum_comp e (fun u => if keep (book (wired s) b u) &&
    (guess (book (wired s) b u) == read (book (wired s) a u) j) then (1:ℕ) else 0)]
  refine sum_congr rfl fun u _ => ?_
  have x : book (wired s) b (e u) = book (wired s) b u := indistinct _ _ _ _ gone _
  have y : read (book (wired s) a (e u)) j = !read (book (wired s) a u) j := opposite _ _ _ h _
  rw [x,y]
  cases guess (book (wired s) b u) <;> cases read (book (wired s) a u) j <;> rfl

def Retains := ∃ f : Report (Fin n) → Report (Fin n),
  ∀ u, f (book (wired s) b u) = book (wired s) a u

theorem retains_iff :
    Retains s a b ↔ ∀ i, a i = true → b i = true ∧ s a i = s b i := by
  constructor
  · rintro ⟨f,hf⟩ i hi
    by_contra! h
    have bad : b i = false ∨ s a i ≠ s b i := by cases e : b i <;> simp_all
    let u : Data n := ((zeroes n,zeroes n),zeroes n,zeroes n)
    have eq := (hf (other (s a i) i u)).symm.trans
      ((congrArg f (indistinct _ _ _ _ bad _)).trans (hf u))
    have t := opposite s a i hi u
    rw [eq] at t
    exact (Bool.eq_not_self _).mp t
  · refine fun h => ⟨restrictTo a,fun u => ?_⟩
    refine Report.ext rfl rfl rfl ?_
    funext i
    cases e : a i with
    | false => simp [restrictTo,book,wired,plain,see,world,ink,e]
    | true =>
      obtain ⟨l,k⟩ := h i e
      simp [restrictTo,book,wired,plain,see,world,swapLamps,e,l,k]

theorem broken (i : Fin n) (h : a j = true) (p : NextTo i j) :
    ¬ Retains switchAt a (StillGround.flip i a) := by
  intro g
  exact (switch_iff a i j).mpr p (((retains_iff _ _ _).mp g j h).2.symm)

end ClockNetwork.Resident.Ring
