import SignalInfo.GMT.Equivalence

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Intertwining exponentials of Hermitian matrices also intertwines
their generators. The intertwiner can be singular. -/
theorem unravel {T H : CMat E} (a : T.IsHermitian) (b : H.IsHermitian)
    (P : CMat E) (eq : exp ℝ T * P = P * exp ℝ H) : T * P = P * H := by
  let U := a.eigenvectorUnitary
  let V := b.eigenvectorUnitary
  let X := U.valᴴ * P * V.val
  let f i := Real.exp (a.eigenvalues i)
  let g i := Real.exp (b.eigenvalues i)
  have e : D f * X = X * D g := by
    rw [exp_spec a,exp_spec b] at eq
    have v := congrArg (fun M => U.valᴴ * M * V.val) eq
    change U.valᴴ * (U.val * D f * U.valᴴ * P) * V.val =
      U.valᴴ * (P * (V.val * D g * V.valᴴ)) * V.val at v
    simp only [← Matrix.mul_assoc,left,Matrix.one_mul] at v
    rw [Matrix.mul_assoc _ V.valᴴ V.val,left,Matrix.mul_one] at v
    simpa only [X,Matrix.mul_assoc] using v
  have d : D a.eigenvalues * X = X * D b.eigenvalues := by
    ext i j
    have r := congrArg (fun M => M i j) e
    simp only [D,mul_diagonal,diagonal_mul] at r ⊢
    by_cases z : X i j = 0
    · simp [z]
    rw [mul_comm (X i j)] at r
    have t : a.eigenvalues i = b.eigenvalues j :=
      Real.exp_injective (Complex.ofReal_inj.mp (mul_right_cancel₀ z r))
    rw [t,mul_comm]
  have h := congrArg (fun M => U.val * M * V.valᴴ) d
  dsimp only [X] at h
  simp only [← Matrix.mul_assoc,right,Matrix.one_mul] at h
  rw [Matrix.mul_assoc _ V.val V.valᴴ,right,Matrix.mul_one] at h
  rw [spec a,spec b]
  simpa only [U,V,Matrix.mul_assoc] using h

theorem basisExp (U : Frame E) (x : E → ℝ) :
    exp ℝ (inBasis U x) = inBasis U (fun i => Real.exp (x i)) := by
  let u : (CMat E)ˣ := ⟨U.val,U.valᴴ,right U,left U⟩
  have a := exp_units_conj ℝ u (D x)
  rw [exponential] at a
  exact a

theorem logOnRange {X H : CMat E} (x : X.PosSemidef) (h : H.IsHermitian)
    (eq : exp ℝ H * X = X * X) : vNEntropy x.isHermitian = -(X * H).trace.re := by
  let U := x.isHermitian.eigenvectorUnitary
  let r := x.isHermitian.eigenvalues
  let L := inBasis U (fun i => Real.log (r i))
  have e : X = inBasis U r := spec x.isHermitian
  have t : X * exp ℝ L = X * X := by
    rw [e,basisExp,inBasis_mul,inBasis_mul]
    congr 1
    funext i
    rcases (show 0 ≤ r i from x.eigenvalues_nonneg i).eq_or_lt with z | p
    · rw [← z,zero_mul,zero_mul]
    rw [Real.exp_log p]
  have c := unravel h (show L.IsHermitian from inBasis_star _ _) X (eq.trans t.symm)
  rw [trace_mul_comm,c]
  have q : (X * L).trace.re = ∑ i, r i * Real.log (r i) := by
    rw [e,inBasis_mul,traceBasis,Complex.ofReal_re]
  rw [q]
  rfl

theorem productEntropy {T X : CMat E} (h : T.IsHermitian) (x : X.PosSemidef)
    (q : E → ℝ) (pos : ∀ i, 0 ≤ q i) (eq : X = exp ℝ T * D q)
    (com : exp ℝ T * D (Real.log ∘ q) = D (Real.log ∘ q) * exp ℝ T) :
    vNEntropy x.isHermitian = -(X * T).trace.re - (X * D (Real.log ∘ q)).trace.re := by
  let L := D (Real.log ∘ q)
  have c : Commute T L := unravel h h L com
  have f : exp ℝ L * D q = D q * D q := by
    unfold L
    rw [exponential,D,D,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    rcases (pos i).eq_or_lt with z | p
    · simp [← z]
    simp [Real.exp_log p]
  have g : D q * exp ℝ T = exp ℝ T * D q := by
    have a := x.isHermitian.eq
    rwa [eq,conjTranspose_mul,ds,(expDef h).isHermitian.eq] at a
  have b : exp ℝ (T + L) * X = X * X := by
    have w : exp ℝ L * exp ℝ T = exp ℝ T * exp ℝ L := by
      rw [← exp_add_of_commute c.symm,add_comm,exp_add_of_commute c]
    rw [exp_add_of_commute c,eq,Matrix.mul_assoc,← Matrix.mul_assoc (exp ℝ L),w,
      Matrix.mul_assoc (exp ℝ T) (exp ℝ L),f,Matrix.mul_assoc _ (D q),
      ← Matrix.mul_assoc (D q),g,Matrix.mul_assoc]
  rw [logOnRange x (h.add (show L.IsHermitian from ds _)) b,Matrix.mul_add,trace_add,
    Complex.add_re,neg_add,sub_eq_add_neg]

end SignalRead.Extension
