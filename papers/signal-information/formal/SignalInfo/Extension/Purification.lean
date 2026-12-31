import SignalInfo.Extension.Rigidity

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
variable {F : Type} [Fintype F] [DecidableEq F]
variable {J : Matrix F E ℂ}

theorem overlapBound [Nonempty F] (j : Jᴴ * J = 1) (A B : Matrix F E ℂ) :
    (Aᴴ * B).trace.re ≤ root (Aᴴ * A) (Bᴴ * B) := by
  let P := A * Jᴴ
  let Q := B * Jᴴ
  have f (Y : Matrix F E ℂ) : (Y * Jᴴ)ᴴ * (Y * Jᴴ) = J * (Yᴴ * Y) * Jᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have r : root (Pᴴ * P) (Qᴴ * Q) = root (Aᴴ * A) (Bᴴ * B) := by
    rw [root,root,f,f,sqrtIso j (posSemidef_conjTranspose_mul_self A),
      sqrtIso j (posSemidef_conjTranspose_mul_self B)]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Jᴴ J,j,Matrix.mul_one,Matrix.mul_assoc J,nuclearIso J J j j]
  have e : (Pᴴ * Q).trace = (Aᴴ * B).trace := by
    rw [show P = A * Jᴴ from rfl,show Q = B * Jᴴ from rfl,
      conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,j,Matrix.one_mul]
  rw [← r,← e,root_symm,root]
  obtain ⟨U,u⟩ := unitaryPolar P
  obtain ⟨V,v⟩ := unitaryPolar Q
  have t : (Pᴴ * Q).trace = ((CFC.sqrt (Qᴴ * Q) * CFC.sqrt (Pᴴ * P)) *
      (U.valᴴ * V.val)).trace := by
    conv_lhs => rw [u,v,conjTranspose_mul,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [t]
  exact dual_norm _ _ (frame_norm (star U * V)).le

end

def corner (X : Density) (m : ℕ) : CMat (Fin m) :=
  Matrix.of fun i j => X.ρ i j

/-- An infinite positive joint Gram kernel. Its diagonal blocks are
the two density matrices and the off-diagonal block pairs their
purification vectors. -/
def Joint (X Y : Density) (w : ℕ → ℕ → ℂ) :=
  ∀ m, let C : CMat (Fin m) := Matrix.of fun i j : Fin m => w i j
       (fromBlocks (corner X m) C Cᴴ (corner Y m)).PosSemidef

theorem realizeJoint {X Y : Density} {w : ℕ → ℕ → ℂ} (h : Joint X Y w) (m : ℕ) :
    ∃ A B : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ,
      Aᴴ * A = corner X m ∧ Bᴴ * B = corner Y m ∧
      Aᴴ * B = Matrix.of fun i j : Fin m => w i j := by
  obtain ⟨M,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h m).nonneg
  refine ⟨M.submatrix id Sum.inl,M.submatrix id Sum.inr,?_,?_,?_⟩
  · ext i j
    exact congrArg (fun Z => Z (.inl i) (.inl j)) e.symm
  · ext i j
    exact congrArg (fun Z => Z (.inr i) (.inr j)) e.symm
  · ext i j
    exact congrArg (fun Z => Z (.inl i) (.inr j)) e.symm

end SignalRead.Extension
