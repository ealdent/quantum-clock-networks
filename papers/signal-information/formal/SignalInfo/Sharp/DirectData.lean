import SignalInfo.Sharp.Conditional
import SignalInfo.Sharp.Blocks

/-! The two choices of state and reference for the direct entropy test.
We diagonalize each block separately, including blocks of zero mass. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalRead.Extension SignalInfo SignalLab Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem positiveNuclear {A : CMat E} (a : A.PosSemidef) :
    nuclear A = A.trace.re := by
  rw [nuclear,a.isHermitian.eq,CFC.sqrt_unique rfl a.nonneg]

theorem siteColumn (U : Fin n → CMat E) (i : Fin n) :
    site U * J i = J i * U i := by
  ext ⟨j,u⟩ v
  by_cases e : j = i
  · subst j
    simp [Matrix.mul_apply,J,site,flat,comp_apply]
  simp [Matrix.mul_apply,J,site,flat,comp_apply,e]

variable {X : CMat (Fin n × E)}

theorem pinchedBasis (x : X.PosSemidef) (tx : X.trace = 1) :
    ∃ (V : Frame (Fin n × E)) (q : Fin n × E → ℝ), (∀ i, 0 ≤ q i) ∧
      (∑ i, q i) = 1 ∧ inBasis V q = dephase Prod.fst X ∧
      (∀ i, (V.valᴴ * X * V.val) i i = ↑(q i)) ∧
      vNEntropy (dephasePos Prod.fst x).isHermitian = -(∑ i, q i * Real.log (q i)) := by
  have b (i) : (blk X i i).PosSemidef := by
    rw [← compress]
    exact x.conjTranspose_mul_mul_same _
  let U (i) := (b i).isHermitian.eigenvectorUnitary
  let q (z : Fin n × E) := (b z.1).isHermitian.eigenvalues z.2
  have l : (site (fun i => (U i).val))ᴴ * site (fun i => (U i).val) = 1 := by
    rw [siteStar,siteProduct]
    simp only [left,siteId]
  let V : Frame (Fin n × E) := ⟨_,mem_unitaryGroup_iff'.mpr l⟩
  have s (i) : blk X i i = (U i).val * D ((b i).isHermitian.eigenvalues) * (U i).valᴴ :=
    spec (b i).isHermitian
  have m : D q = site (fun i => D ((b i).isHermitian.eigenvalues)) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases e : i = j
    · subst j
      simp [site,flat,comp_apply,D,q,diagonal_apply]
    simp [site,flat,comp_apply,D,e]
  have y : inBasis V q = dephase Prod.fst X := by
    unfold inBasis V
    simp only [m,siteStar,siteProduct,← s]
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases e : i = j
    · subst j
      simp [site,flat,comp_apply,blk,dephase]
    simp [site,flat,comp_apply,e,dephase]
  have d (i) : blk (V.valᴴ * X * V.val) i i = D ((b i).isHermitian.eigenvalues) := by
    have k : V.val * J i = J i * (U i).val := siteColumn _ _
    rw [← compress,← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,
      Matrix.mul_assoc _ V.val (J i),k,conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (J i)ᴴ X,Matrix.mul_assoc _ _ (J i),compress]
    conv_lhs => rw [s]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul,Matrix.mul_assoc,left,
        Matrix.mul_one]
  refine ⟨V,q,fun i => (b i.1).eigenvalues_nonneg _,?_,y,?_,?_⟩
  · have t := traceBasis V q
    rw [y] at t
    have h : (dephase Prod.fst X).trace = 1 := by
      simpa [Matrix.trace,dephase] using tx
    simpa using congrArg Complex.re (t.symm.trans h)
  · rintro ⟨i,a⟩
    change blk (V.valᴴ * X * V.val) i i a a = _
    rw [d,D,diagonal_apply_eq]
  · exact vNEntropy_eq_of_unitary_diag _ _ (left V) (right V) q y.symm

theorem dephaseTrace {T : CMat (Fin n × E)} {z : ℝ} (tx : X.trace = 1)
    (d : ∀ i, blk T i i = z • (1 : CMat E)) :
    (dephase Prod.fst X * T).trace.re = z := by
  have e : dephase Prod.fst X = site (fun i => blk X i i) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j
    · subst j
      simp [dephase,site,flat,comp_apply,blk]
    simp [dephase,site,flat,comp_apply,h]
  have t : ∑ i, (blk X i i).trace.re = 1 := by
    simpa only [blk,Matrix.trace,diag_apply,of_apply,Fintype.sum_prod_type,Complex.re_sum,
      Complex.one_re] using congrArg Complex.re tx
  rw [e,trace_mul_comm,traceSite]
  simp only [d,Matrix.smul_mul,Matrix.one_mul,trace_smul,Complex.smul_re,smul_eq_mul,
    ← Finset.mul_sum,t,mul_one]

theorem polarTotal (x : X.PosSemidef) (tx : X.trace = 1) :
    (∑ i, ∑ j, nuclear (blk X i j)) = 1 + offMass X := by
  have t : ∑ i, (blk X i i).trace.re = 1 := by
    simpa only [blk,Matrix.trace,diag_apply,of_apply,Fintype.sum_prod_type,Complex.re_sum,
      Complex.one_re] using congrArg Complex.re tx
  rw [offMass,← t,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i (fun j => (blk X i j).trace.re)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases d : i = j
  · subst j
    simp only [if_true,add_zero]
    apply positiveNuclear
    rw [← compress]
    exact x.conjTranspose_mul_mul_same _
  simp [d]

variable {p : Fin n → ℝ}

theorem signalTest (R : Ensemble n E) (hp : ∀ i, 0 < p i) :
    (∑ i, ∑ j, Real.sqrt (p i) * Real.sqrt (p j) * nuclear (blk (R.density p) i j)) =
      collision p + cross p R := by
  rw [collision,cross,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i (fun j => p i ^ 2)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [R.inter hp,normScale (Real.sqrt_nonneg _),crossNormAny,R.output,R.output,
    ← Real.sqrt_mul (hp i).le,← mul_assoc,Real.mul_self_sqrt (mul_pos (hp i) (hp j)).le]
  by_cases d : i = j
  · subst j
    simp [root,R.sq,positiveNuclear (R.ps i),R.tr,sq]
  simp [d]

theorem signalTrace (R : Ensemble n E) {T : CMat (Fin n × E)}
    (sp : ∑ i, p i = 1) (d : ∀ i, blk T i i = p i • (1 : CMat E)) :
    (D (fun z : Fin n × E => R.weights z.1 z.2) * T).trace.re = 1 := by
  have e (i : Fin n) (j : E) : T (i,j) (i,j) = ↑(p i) := by
    change blk T i i j j = _
    simp [d,Matrix.smul_apply,Complex.real_smul]
  simp only [D,Matrix.trace,diag_apply,Fintype.sum_prod_type,diagonal_mul,
    e,Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re,← Finset.sum_mul,
    R.normalized,one_mul,sp]

end SignalRead.Sharp
