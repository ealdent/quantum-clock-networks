import SignalInfo.Extension.GoldenRank
import SignalInfo.Extension.Transport

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

variable {M : RMat (Fin n)} {i j l : Fin n} {V W : CMat E}

/-- No unitary extension of the input contractions is required. -/
structure EdgeData (M : RMat (Fin n)) (U : Blocks (Fin n) E)
    (q : Fin n → E → ℝ) : Prop where
  one : ∀ i, U i i = 1
  adj : ∀ i j, U j i = (U i j)ᴴ
  small : ∀ i j, ‖U i j‖ ≤ 1
  move : ∀ i j, 0 < M i j → U i j * D (q j) = D (q i) * U i j

/-- An ordered product along a positive walk. The map goes from the
last fibre to the first, with no invertibility assumed on either. -/
inductive Route (M : RMat (Fin n)) (U : Blocks (Fin n) E) (i : Fin n) :
    Fin n → CMat E → Prop
  | nil : Route M U i i 1
  | step {j k : Fin n} {V : CMat E} :
      Route M U i j V → 0 < M j k → Route M U i k (V * U j k)

theorem Route.single (h : 0 < M i j) : Route M U i j (U i j) := by
  simpa only [Matrix.one_mul] using (Route.nil (U := U)).step h

theorem Route.join (a : Route M U i j V) (b : Route M U j l W) :
    Route M U i l (V * W) := by
  induction b with
  | nil => simpa using a
  | step _ p ih => rw [← Matrix.mul_assoc]; exact .step ih p

theorem Route.back (k : M.IsHermitian) (u : EdgeData M U q) (a : Route M U i j V) :
    Route M U j i Vᴴ := by
  induction a with
  | nil => simpa using (Route.nil (M := M) (U := U) (i := i))
  | @step j l V _ p ih =>
    have s : M l j = M j l := by simpa using k.apply j l
    rw [conjTranspose_mul,← u.adj]
    exact (Route.single (by rwa [s])).join ih

theorem Route.move (u : EdgeData M U q) (a : Route M U i j V) :
    V * D (q j) = D (q i) * V := by
  induction a with
  | nil => simp
  | step _ p ih => rw [Matrix.mul_assoc,u.move _ _ p,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem Route.small [Nonempty E] (u : EdgeData M U q) (a : Route M U i j V) :
    ‖V‖ ≤ 1 := by
  induction a with
  | nil => exact norm_one.le
  | @step j l V _ _ ih =>
    exact (norm_mul_le V (U j l)).trans (mul_le_one₀ ih (norm_nonneg _) (u.small j l))

theorem existsRoute (m : ∀ i j, 0 ≤ M i j) (h : exp ℝ M i j ≠ 0) :
    ∃ V, Route M U i j V := by
  have t (r : ℕ) (j : Fin n) (e : (M^r) i j ≠ 0) : ∃ V, Route M U i j V := by
    induction r generalizing j with
    | zero =>
      by_cases z : i = j
      · subst j; exact ⟨1,.nil⟩
      simp [z] at e
    | succ r ih =>
      rw [pow_succ,Matrix.mul_apply] at e
      obtain ⟨l,_,a⟩ := exists_ne_zero_of_sum_ne_zero e
      obtain ⟨b,c⟩ := mul_ne_zero_iff.mp a
      obtain ⟨V,w⟩ := ih l b
      exact ⟨_,w.step ((m l j).lt_of_ne c.symm)⟩
  by_contra bad
  apply h
  apply (exp_entry M i j).unique
  have z (r : ℕ) : (M^r) i j = 0 := by_contra fun e => bad (t r j e)
  simpa only [z,smul_zero] using (hasSum_zero (α := ℝ) (β := ℕ))


/-- Choose a root and a transport in every component. -/
theorem routeRoots (k : M.IsHermitian) (u : EdgeData M U q) :
    ∃ (r : Fin n → Fin n) (V : Fin n → CMat E),
      (∀ i, Route M U i (r i) (V i)) ∧
      ∀ i j W, Route M U i j W → r i = r j := by
  let C (i : Fin n) : Set (Fin n) := {j | ∃ V, Route M U i j V}
  have h (i : Fin n) : (C i).Nonempty := ⟨i,1,.nil⟩
  let r i := (h i).choose
  have a (i : Fin n) : ∃ V, Route M U i (r i) V := (h i).choose_spec
  choose V v using a
  refine ⟨r,V,v,?_⟩
  intro i j W w
  have e : C i = C j := by
    ext l
    constructor
    · rintro ⟨A,t⟩
      exact ⟨_,(w.back k u).join t⟩
    · rintro ⟨A,t⟩
      exact ⟨_,w.join t⟩
  have same (s t : Set (Fin n)) (a : s.Nonempty) (b : t.Nonempty) (f : s = t) :
      a.choose = b.choose := by subst t; rfl
  exact same _ _ (h i) (h j) e

end SignalRead.Extension
