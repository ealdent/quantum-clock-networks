import SignalInfo.Sharp.BlockBasic

/-! The trace norm of a rectangular block agrees with the norm of its
zero extension. This identifies the statistic in the bound directly
on the coordinate spaces of each pair of blocks. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalInfo Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- A literal rectangular block. The two indexing types can have different sizes. -/
def rectBlock (ℓ : E → Fin n) (X : CMat E) (i j : Fin n) :
    Matrix {u // ℓ u = i} {v // ℓ v = j} ℂ :=
  X.submatrix Subtype.val Subtype.val

/-- Isometric embedding of the rows and columns need not use the same domain. -/
theorem nuclearRectIso {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (L : Matrix E A ℂ) (R : Matrix E B ℂ) (l : Lᴴ * L = 1) (r : Rᴴ * R = 1)
    (X : Matrix A B ℂ) : nuclear (L * X * Rᴴ) = (CFC.sqrt (Xᴴ * X)).trace.re := by
  have e : (L * X * Rᴴ)ᴴ * (L * X * Rᴴ) = R * (Xᴴ * X) * Rᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Lᴴ L,l,Matrix.mul_one]
  rw [nuclear,e,sqrtIso r (posSemidef_conjTranspose_mul_self X),trace_mul_cycle,r,Matrix.one_mul]

theorem blockNorm (ℓ : E → Fin n) (X : CMat E) (i j : Fin n) :
    nuclear (blockSlice ℓ X i j) =
      (CFC.sqrt ((rectBlock ℓ X i j)ᴴ * rectBlock ℓ X i j)).trace.re := by
  let V (k : Fin n) : Matrix E {u // ℓ u = k} ℂ :=
    Matrix.of fun u b => if u = b.val then 1 else 0
  have iso (k : Fin n) : (V k)ᴴ * V k = 1 := by
    ext u v
    simp [V,Matrix.mul_apply,one_apply,Subtype.val_inj,eq_comm]
  have e : blockSlice ℓ X i j = V i * rectBlock ℓ X i j * (V j)ᴴ := by
    ext u v
    by_cases h : ℓ u = i
    · have eu (a : {x // ℓ x = i}) : u = a.val ↔ (⟨u,h⟩ : {x // ℓ x = i}) = a :=
        ⟨fun z => Subtype.ext z, fun z => congrArg Subtype.val z⟩
      by_cases k : ℓ v = j
      · have ev (a : {x // ℓ x = j}) : v = a.val ↔ (⟨v,k⟩ : {x // ℓ x = j}) = a :=
          ⟨fun z => Subtype.ext z, fun z => congrArg Subtype.val z⟩
        simp [blockSlice,rectBlock,V,Matrix.mul_apply,h,k,eu,ev]
      · have ev (a : {x // ℓ x = j}) : v ≠ a.val := fun z => k (z.symm ▸ a.property)
        simp [blockSlice,V,Matrix.mul_apply,k,ev]
    · have eu (a : {x // ℓ x = i}) : u ≠ a.val := fun z => h (z.symm ▸ a.property)
      simp [blockSlice,V,Matrix.mul_apply,h,eu]
  rw [e,nuclearRectIso _ _ (iso i) (iso j)]

theorem blockMassRect (ℓ : E → Fin n) (X : CMat E) :
    blockMass ℓ X = ∑ i, ∑ j, if i = j then 0 else
      (CFC.sqrt ((rectBlock ℓ X i j)ᴴ * rectBlock ℓ X i j)).trace.re := by
  simp only [blockMass,blockNorm]

end SignalRead.Sharp
