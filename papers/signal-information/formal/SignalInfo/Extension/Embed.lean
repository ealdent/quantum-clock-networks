import SignalInfo.Extension.Upper

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {d : ℕ}

def padded (X : CMat (Fin d)) (a b : ℕ) : ℂ :=
  if i : a < d then if j : b < d then X ⟨a,i⟩ ⟨b,j⟩ else 0 else 0

def inc (d m : ℕ) : Matrix (Fin m) (Fin d) ℂ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

theorem paddedEq (X : CMat (Fin d)) (m : ℕ) :
    (Matrix.of fun i j : Fin m => padded X i j) = inc d m * X * (inc d m)ᴴ := by
  ext i j
  by_cases a : i.val < d
  · have h (k : Fin d) : i.val = k.val ↔ (⟨i.val,a⟩ : Fin d) = k := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    by_cases b : j.val < d
    · have t (k : Fin d) : j.val = k.val ↔ (⟨j.val,b⟩ : Fin d) = k := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
      simp [padded,a,b,inc,Matrix.mul_apply,h,t]
    · have t (k : Fin d) : j.val ≠ k.val := fun e => b (e.symm ▸ k.isLt)
      simp [padded,b,inc,Matrix.mul_apply,t]
  · have h (k : Fin d) : i.val ≠ k.val := fun e => a (e.symm ▸ k.isLt)
    simp [padded,a,inc,Matrix.mul_apply,h]

theorem paddedMass {X : CMat (Fin d)} (t : X.trace = 1) {m : ℕ} (h : d ≤ m) :
    (∑ a ∈ range m, (padded X a a).re) = 1 := by
  rw [← sum_subset (range_mono h) (by
    intro i _ hi
    simp [padded,mt mem_range.mpr hi])]
  rw [Finset.sum_range]
  simpa [padded,Matrix.trace] using congrArg Complex.re t

def extend (R : Ensemble n (Fin d)) (i : Fin n) : Density where
  ρ := padded (R.state i)
  pos m := by
    rw [paddedEq]
    exact (R.ps i).mul_mul_conjTranspose_same _
  diag a := by
    by_cases h : a < d
    · have q := (R.ps i).2 (Pi.single (⟨a,h⟩ : Fin d) 1)
      have e : star (Pi.single (⟨a,h⟩ : Fin d) 1 : Fin d → ℂ) = Pi.single ⟨a,h⟩ 1 := by
        ext j
        simp [Pi.single_apply]
      simpa [padded,h,e] using q
    simp [padded,h]
  mass := by
    rw [← paddedMass (R.tr i) (le_refl d)]
    exact hasSum_sum_of_ne_finset_zero (fun b hb => by simp [padded,mt mem_range.mpr hb])

def inclusion (d m : ℕ) : Matrix (Fin m ⊕ Unit) (Fin d) ℂ :=
  Matrix.of (Sum.elim (inc d m) (fun _ _ => 0))

theorem inclusionIso {m : ℕ} (h : d ≤ m) :
    (inclusion d m)ᴴ * inclusion d m = (1 : CMat (Fin d)) := by
  ext a b
  have e (k : Fin m) : k.val = a.val ↔ k = Fin.castLE h a := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  have f (k : Fin m) : k.val = b.val ↔ k = Fin.castLE h b :=
    ⟨fun z => Fin.ext z, fun z => congrArg Fin.val z⟩
  simp only [Matrix.mul_apply,inclusion,of_apply,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,conjTranspose_apply,inc,e,f]
  simp [one_apply,eq_comm]

theorem cutExtend (R : Ensemble n (Fin d)) {m : ℕ} (h : d ≤ m) (i : Fin n) :
    (flagged (extend R) m).state i = inclusion d m * R.state i * (inclusion d m)ᴴ := by
  have t : (extend R i).tail m = 0 := sub_eq_zero.mpr (paddedMass (R.tr i) h).symm
  change (extend R i).cut m = _
  rw [Density.cut,t]
  change fromBlocks (Matrix.of fun a b : Fin m => padded (R.state i) a b)
    0 0 (D (fun _ : Unit => 0)) = _
  rw [paddedEq]
  ext (a | a) (b | b) <;> simp [inclusion,Matrix.mul_apply,D]

end SignalRead.Extension
