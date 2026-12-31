import SignalInfo.Extension.Transport

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {M : RMat (Fin n)} {U : Blocks (Fin n) E}

/-- Choose a root and a transport in every component. -/
theorem rootFrames (k : M.IsHermitian) (u : Connection U) :
    ∃ (r : Fin n → Fin n) (V : Fin n → Frame E),
      (∀ i, Walk M U i (r i) (V i)) ∧
      ∀ i j W, Walk M U i j W → r i = r j := by
  let C (i : Fin n) : Set (Fin n) := {j | ∃ V, Walk M U i j V}
  have h (i : Fin n) : (C i).Nonempty := ⟨i,1,.nil⟩
  let r i := (h i).choose
  have a (i : Fin n) : ∃ V, Walk M U i (r i) V := (h i).choose_spec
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

variable [Nonempty E] {X : CMat (Fin n × E)} {q : Fin n → E → ℝ}

/-- After a change of frame, the Gram blocks are the optimal overlaps
times a single diagonal density per component. -/
theorem gauge (m : ∀ i j, 0 ≤ M i j) (k : M.IsHermitian) (u : Connection U)
    (x : X.IsHermitian)
    (eq : ∀ i j, blk X i j = exp ℝ (coupled M U) i j * D (q j))
    (diag : ∀ i, blk X i i = exp ℝ M i i • D (q i)) :
    ∃ (V : Fin n → Frame E) (r : Fin n → Fin n),
      (∀ i j, exp ℝ M i j ≠ 0 → r i = r j) ∧
      ∀ i j, (V i).valᴴ * blk X i j * (V j).val = exp ℝ M i j • D (q (r j)) := by
  have d i := (eq i i).symm.trans (diag i)
  have f {i j : Fin n} {W : Frame E} (w : Walk M U i j W) :
      blk X j i = exp ℝ M j i • (W.valᴴ * D (q i)) :=
    (eq j i).trans (heatOnSupport m u _ w (d i))
  have adj (i j : Fin n) : (blk X j i)ᴴ = blk X i j := by
    ext a b
    exact x.apply (i,a) (j,b)
  have sym (i j : Fin n) : exp ℝ M j i = exp ℝ M i j := by
    have h := (expDef (toComplex_isHermitian k)).isHermitian.apply i j
    rw [← complexExp] at h
    simpa [toComplex] using h
  have move {i j : Fin n} {W : Frame E} (w : Walk M U i j W) :
      W.valᴴ * D (q i) * W.val = D (q j) := by
    have t := adj j i
    rw [f (w.back k u),f w,sym i j,conjTranspose_smul,star_trivial,
      conjTranspose_mul,ds,conjTranspose_conjTranspose] at t
    have e := smul_right_injective (CMat E) (w.positive m).ne' t
    change D (q j) * W.valᴴ = W.valᴴ * D (q i) at e
    rw [← e,Matrix.mul_assoc,left,Matrix.mul_one]
  obtain ⟨r,V,w,s⟩ := rootFrames k u
  have same (i j : Fin n) (h : exp ℝ M i j ≠ 0) : r i = r j := by
    obtain ⟨W,p⟩ := existsWalk m u h
    exact s i j W p
  refine ⟨V,r,same,?_⟩
  intro i j
  by_cases h : exp ℝ M i j = 0
  · have t := domination _ _ (coupledBound m u) i j
    rw [h,norm_le_zero_iff] at t
    simp [eq,t,h]
  have a : Walk M U j (r i) (V j) := by rw [same i j h]; exact w j
  have b := f (a.join ((w i).back k u))
  change blk X i j = exp ℝ M i j • (((V j).val * (V i).valᴴ)ᴴ * D (q j)) at b
  rw [b,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul,move (w j)]

end SignalRead.Extension
