import TorusQuadraticTestBase

/-! # A five-occupation experiment entirely inside the neutral sector -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Quadrature
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
namespace Scale
open TorusRead (balanced balanced_unit)
variable (g : Fin 5)

theorem allowed (n : ℕ) : momentum (occ (.inl g) n) = 0 := by
  funext i
  simp [momentum,occ,component]

def atom (n : ℕ) : neutral := ket _ (allowed g n)

theorem atom_unit (n : ℕ) : ‖atom g n‖ = 1 := ket_unit _ _

theorem orthogonal {n k : ℕ} (hn : n ≠ k) : ⟪atom g n,atom g k⟫_ℂ = 0 :=
  TorusRead.ket_orthogonal (allowed g n) (allowed g k) (mt (occ_iff _ _ _).mp hn)

/-- Only a single occupation or a balanced real superposition of one occupation
    and the vacuum. The two terms of the latter are combined coherently. -/
def Tiny (x : ↥neutral) : Prop :=
  (∃ n : ℕ, n ≤ 4 ∧ x = atom g n) ∨
  (∃ n : ℕ, n ≤ 4 ∧ n ≠ 0 ∧ ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ x = balanced (atom g n) (atom g 0) z)

theorem balanced_orthogonal {n : ℕ} (hn : n ≠ 0) :
    ⟪balanced (atom g n) (atom g 0) 1,balanced (atom g n) (atom g 0) (-1)⟫_ℂ = 0 := by
  simp only [balanced,one_smul,neg_one_smul,inner_smul_right,inner_smul_left,inner_add_right,
    inner_add_left,inner_neg_right,orthogonal g hn,orthogonal g hn.symm,
    inner_self_eq_norm_sq_to_K,atom_unit]
  ring

theorem balanced_entry {n : ℕ} (A : ↥neutral →L[ℂ] ↥neutral)
    (hu : ⟪atom g n,A (atom g 0)⟫_ℂ = 0) (hv : ⟪atom g 0,A (atom g n)⟫_ℂ = 0) :
    ⟪balanced (atom g n) (atom g 0) 1,A (balanced (atom g n) (atom g 0) (-1))⟫_ℂ =
      (⟪atom g n,A (atom g n)⟫_ℂ - ⟪atom g 0,A (atom g 0)⟫_ℂ)/2 := by
  have he : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^2 = 1 / 2 := by
    rw [← Complex.ofReal_pow,TorusRead.half_sq,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  simp only [balanced,one_smul,neg_one_smul,map_add,map_neg,map_smul,inner_smul_right,
    inner_smul_left,inner_add_right,inner_add_left,inner_neg_right,Complex.conj_ofReal,hu,hv]
  linear_combination (⟪atom g n,A (atom g n)⟫_ℂ - ⟪atom g 0,A (atom g 0)⟫_ℂ) * he

#print axioms atom_unit
#print axioms balanced_orthogonal
#print axioms balanced_entry
end Scale
end ADM.Quantum.AntiWick.Infinite.Quadrature
