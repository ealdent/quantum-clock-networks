import SignalInfo.GMT.Statements
import SignalInfo.GMT.Unitary

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
variable {F : Type} [Fintype F] [DecidableEq F]

omit [Fintype E] in
theorem inclusionOf (f : E → F) (h : Function.Injective f) :
    ∃ J : Matrix F E ℂ, Jᴴ * J = (1 : CMat E) := by
  refine ⟨Matrix.of fun a b => if a = f b then 1 else 0,?_⟩
  ext i j
  simp [Matrix.mul_apply,h.eq_iff,one_apply,eq_comm]

theorem sqrtIso {V : Matrix F E ℂ} (v : Vᴴ * V = 1) {A : CMat E} (a : A.PosSemidef) :
    CFC.sqrt (V * A * Vᴴ) = V * CFC.sqrt A * Vᴴ := by
  apply CFC.sqrt_unique _ ((CFC.sqrt_nonneg A).posSemidef.mul_mul_conjTranspose_same V).nonneg
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Vᴴ V,v,Matrix.mul_one,Matrix.mul_assoc V,
    CFC.sqrt_mul_sqrt_self _ a.nonneg]

theorem normScale {X : CMat E} {r : ℝ} (h : 0 ≤ r) :
    nuclear (r • X) = r * nuclear X := by
  have e : CFC.sqrt ((r • X)ᴴ * (r • X)) = r • CFC.sqrt (Xᴴ * X) := by
    apply CFC.sqrt_unique _ (smul_nonneg h (CFC.sqrt_nonneg _))
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg]
  rw [nuclear,e,trace_smul,Complex.smul_re,smul_eq_mul,nuclear]

/-- Isometric embeddings preserve the nuclear norm, including zero padding. -/
theorem nuclearIso (L R : Matrix F E ℂ) (l : Lᴴ * L = 1) (r : Rᴴ * R = 1)
    (X : CMat E) : nuclear (L * X * Rᴴ) = nuclear X := by
  have e : (L * X * Rᴴ)ᴴ * (L * X * Rᴴ) = R * (Xᴴ * X) * Rᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Lᴴ L,l,Matrix.mul_one]
  rw [nuclear,e,sqrtIso r (posSemidef_conjTranspose_mul_self X),trace_mul_cycle,r,
    Matrix.one_mul,nuclear]

theorem padPolar (J : Matrix F E ℂ) (j : Jᴴ * J = 1) (A : Matrix F E ℂ) :
    ∃ W : Frame F, A * Jᴴ = CFC.sqrt (A * Aᴴ) * W.val := by
  obtain ⟨V,h⟩ := unitaryPolar (A * Jᴴ)ᴴ
  have t : (A * Jᴴ)ᴴᴴ * (A * Jᴴ)ᴴ = A * Aᴴ := by
    rw [conjTranspose_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc A,j,Matrix.mul_one]
  rw [t] at h
  have e := congrArg Matrix.conjTranspose h
  rw [conjTranspose_conjTranspose,conjTranspose_mul,
    (CFC.sqrt_nonneg (A * Aᴴ)).posSemidef.isHermitian.eq] at e
  exact ⟨star V,e⟩

/-- The block fidelity identity for rectangular amplitudes. -/
theorem crossNorm (J : Matrix F E ℂ) (j : Jᴴ * J = 1) (A B : Matrix F E ℂ) :
    nuclear (Aᴴ * B) = root (A * Aᴴ) (B * Bᴴ) := by
  obtain ⟨V,v⟩ := padPolar J j A
  obtain ⟨W,w⟩ := padPolar J j B
  have h : J * (Aᴴ * B) * Jᴴ = V.valᴴ *
      (CFC.sqrt (A * Aᴴ) * CFC.sqrt (B * Bᴴ)) * W.val := by
    calc
      _ = (A * Jᴴ)ᴴ * (B * Jᴴ) := by
        rw [conjTranspose_mul,conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [v,w,conjTranspose_mul,(CFC.sqrt_nonneg (A * Aᴴ)).posSemidef.isHermitian.eq]
        simp only [Matrix.mul_assoc]
  rw [← nuclearIso J J j j,h,root]
  have e := nuclearIso V.valᴴ W.valᴴ
    (by rw [conjTranspose_conjTranspose,right]) (by rw [conjTranspose_conjTranspose,right])
    (CFC.sqrt (A * Aᴴ) * CFC.sqrt (B * Bᴴ))
  rwa [conjTranspose_conjTranspose] at e

/-- Pad the output and the fibre into a common space. The amplitude can be
wide, tall or rank deficient. No isometry from the fibre to the output is needed. -/
theorem crossNormAny (A B : Matrix F E ℂ) :
    nuclear (Aᴴ * B) = root (A * Aᴴ) (B * Bᴴ) := by
  obtain ⟨L,l⟩ := inclusionOf (Sum.inl : F → F ⊕ E) Sum.inl_injective
  obtain ⟨J,j⟩ := inclusionOf (Sum.inr : E → F ⊕ E) Sum.inr_injective
  have gram : (L * A)ᴴ * (L * B) = Aᴴ * B := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,l,Matrix.mul_one]
  have out (Y : Matrix F E ℂ) :
      CFC.sqrt ((L * Y) * (L * Y)ᴴ) = L * CFC.sqrt (Y * Yᴴ) * Lᴴ := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc L Y Yᴴ,
      sqrtIso l (posSemidef_mul_conjTranspose_self' Y)]
  have h := crossNorm J j (L * A) (L * B)
  rw [gram,root,out,out] at h
  simp only [← Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc _ Lᴴ L,l,Matrix.mul_one,Matrix.mul_assoc L,nuclearIso L L l l] at h
  exact h
end

/-- The inclusion of the i-th summand. -/
def J (i : Fin n) : Matrix (Fin n × E) E ℂ :=
  Matrix.of fun z a => if z = (i,a) then 1 else 0

theorem compress (X : CMat (Fin n × E)) (i j : Fin n) :
    (J i)ᴴ * X * J j = blk X i j := by
  ext a b
  simp [J,Matrix.mul_apply,blk]

theorem isometry (i : Fin n) : (J (E := E) i)ᴴ * J (E := E) i = (1 : CMat E) := by
  ext a b
  simp [J,Matrix.mul_apply,one_apply,eq_comm]

theorem resolution : ∑ i : Fin n, J (E := E) i * (J i)ᴴ = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [J,Matrix.sum_apply,Matrix.mul_apply,one_apply,ite_and]
  simp [apply_ite (starRingEnd ℂ), eq_comm]

theorem blockDef {X : CMat (Fin n × E)} (a : X.PosDef) (i : Fin n) :
    (blk X i i).PosDef := by
  rw [← compress]
  apply a.conjTranspose_mul_mul_same
  intro x y h
  have t := congrArg ((J i)ᴴ.mulVec) h
  simpa only [mulVec_mulVec,isometry,one_mulVec] using t

end SignalRead.GMT
