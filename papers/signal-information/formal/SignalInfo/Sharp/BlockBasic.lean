import SignalInfo.Extension.Separable

/-! A label on each coordinate describes a partition into subspaces of arbitrary
sizes. Each rectangular block is extended by zero inside the original space.
The nuclear norm ignores these extra zero singular values. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalRead.Extension
open SignalInfo SignalLab Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type}

/-- Keep exactly the entries in rows labelled `i` and columns labelled `j`. -/
def blockSlice (ℓ : E → Fin n) (X : CMat E) (i j : Fin n) : CMat E :=
  Matrix.of fun a b => if ℓ a = i ∧ ℓ b = j then X a b else 0

/-- Block dephasing in the indicated basis. -/
def dephase (ℓ : E → Fin n) (X : CMat E) : CMat E :=
  Matrix.of fun a b => if ℓ a = ℓ b then X a b else 0

variable [Fintype E] [DecidableEq E] {X : CMat E}

/-- Sum the off-diagonal trace norms, counting both orientations. -/
def blockMass (ℓ : E → Fin n) (X : CMat E) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else nuclear (blockSlice ℓ X i j)

theorem blockNonneg (ℓ : E → Fin n) (X : CMat E) : 0 ≤ blockMass ℓ X := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact (Complex.nonneg_iff.mp (CFC.sqrt_nonneg _).posSemidef.trace_nonneg).1

theorem dephasePos (ℓ : E → Fin n) (a : X.PosSemidef) : (dephase ℓ X).PosSemidef := by
  let P (i : Fin n) : CMat E := Matrix.diagonal fun u => if ℓ u = i then 1 else 0
  have e : dephase ℓ X = ∑ i, P i * X * (P i)ᴴ := by
    ext u v
    simp [dephase,Matrix.sum_apply,P,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
      Pi.star_def,eq_comm]
  rw [e]
  exact (sum_nonneg fun i _ => (a.mul_mul_conjTranspose_same (P i)).nonneg).posSemidef

theorem totalEntries {G : RMat (Fin n)} (tr : G.trace = 1) :
    1 + (∑ i, ∑ j, if i = j then 0 else G i j) = ∑ i, ∑ j, G i j := by
  rw [← tr,Matrix.trace,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply]
  conv_lhs => lhs; rw [← Fintype.sum_ite_eq i (fun j => G i j)]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

/-- Put a scalar density on a single chosen coordinate from each block.
This is available for every partition with nonempty blocks. -/
theorem blockRealize {ℓ : E → Fin n} (s : Function.Surjective ℓ) {G : RMat (Fin n)}
    (g : G.PosSemidef) (tr : G.trace = 1) (nn : ∀ i j, 0 ≤ G i j) :
    ∃ X : CMat E, ∃ a : X.PosSemidef, X.trace = 1 ∧
      1 + blockMass ℓ X = ∑ i, ∑ j, G i j ∧
      vNEntropy (dephasePos ℓ a).isHermitian - vNEntropy a.isHermitian =
        -(∑ i, G i i * Real.log (G i i)) - seriesEntropy G := by
  choose r rightInv using s
  have inj : Function.Injective r := Function.LeftInverse.injective rightInv
  let U : Matrix E (Fin n) ℂ := Matrix.of fun a i => if a = r i then 1 else 0
  have iso : Uᴴ * U = 1 := by
    ext i j
    simp [U,Matrix.mul_apply,inj.eq_iff,one_apply,eq_comm]
  let X := U * toComplex G * Uᴴ
  have a : X.PosSemidef := (toComplex_posSemidef g).mul_mul_conjTranspose_same _
  have entryAt (M : CMat (Fin n)) (u v : E) :
      (U * M * Uᴴ) u v =
        if u = r (ℓ u) ∧ v = r (ℓ v) then M (ℓ u) (ℓ v) else 0 := by
    have m (x : E) (i : Fin n) : x = r i ↔ x = r (ℓ x) ∧ ℓ x = i := by
      constructor
      · rintro rfl
        simp [rightInv]
      · rintro ⟨e,rfl⟩
        exact e
    by_cases h : u = r (ℓ u)
    · have hu (i) : u = r i ↔ ℓ u = i := (m u i).trans (and_iff_right h)
      by_cases d : v = r (ℓ v)
      · have hv (i) : v = r i ↔ ℓ v = i := (m v i).trans (and_iff_right d)
        rw [if_pos ⟨h,d⟩]
        simp [U,Matrix.mul_apply,hu,hv]
      · have hv (i) : v ≠ r i := fun e => d ((m v i).mp e).1
        simp [U,Matrix.mul_apply,hv]
    · have hu (i) : u ≠ r i := fun e => h ((m u i).mp e).1
      simp [U,Matrix.mul_apply,hu]
  let V (i : Fin n) : Matrix E Unit ℂ := Matrix.of fun u _ => if u = r i then 1 else 0
  have v (i : Fin n) : (V i)ᴴ * V i = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [V,Matrix.mul_apply]
  have f (i j : Fin n) : blockSlice ℓ X i j =
      V i * (G i j • (1 : CMat Unit)) * (V j)ᴴ := by
    ext u w
    simp only [blockSlice,of_apply,X,entryAt,toComplex,Matrix.map_apply,V,
      Matrix.mul_apply,Fintype.sum_unique,conjTranspose_apply,apply_ite star,star_one,star_zero,
      Matrix.smul_apply,Complex.real_smul,one_apply_eq,mul_one]
    by_cases e : u = r i
    · subst u
      by_cases d : w = r j
      · subst w
        simp [rightInv]
      · by_cases h : ℓ w = j <;> simp [rightInv,h,d]
    · by_cases h : ℓ u = i <;> simp [h,e]
  have z : nuclear (1 : CMat Unit) = 1 := by simp [nuclear,Matrix.trace]
  have y (i j : Fin n) : nuclear (blockSlice ℓ X i j) = G i j := by
    rw [f,nuclearIso _ _ (v i) (v j),normScale (nn i j),z,mul_one]
  let q (i : Fin n) := G i i
  have d : (D q).PosSemidef := posSemidef_diagonal_iff.mpr fun i =>
    Complex.nonneg_iff.mpr ⟨nn i i,rfl⟩
  have delta : dephase ℓ X = U * D q * Uᴴ := by
    ext u w
    simp only [dephase,of_apply,X,entryAt,D,diagonal_apply,toComplex,Matrix.map_apply,q]
    by_cases h : ℓ u = ℓ w <;> simp [h]
  refine ⟨X,a,?_,?_,?_⟩
  · unfold X
    rw [trace_mul_cycle,iso,Matrix.one_mul]
    simpa [Matrix.trace,toComplex] using congrArg Complex.ofReal tr
  · simp only [blockMass,y,totalEntries tr]
  · rw [entropyIso iso d _ delta,entropyIso iso (toComplex_posSemidef g) _ rfl,
      seriesEntropy_eq_vNEntropy g tr]
    exact congrArg (· - _) (vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) q (by simp [D]))

end SignalRead.Sharp
