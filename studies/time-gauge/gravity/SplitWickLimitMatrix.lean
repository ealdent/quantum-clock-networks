import SplitWickLimitSymbol

/-! # A fixed functional of the real-input polynomial gives the exact matrix element -/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid MvPolynomial
open scoped ComplexConjugate
set_option maxHeartbeats 750000
variable {α β κ I : Type}

/-- The functional does not depend on the number of lattice sites, the number
of internal waves, their samples, or the particular polynomial being quantized. -/
def extract (s : ℝ) (T : Finset β) (n m : (β × κ) →₀ ℕ) :
    Module.Dual ℂ (MvPolynomial (Label (↥T) κ) ℂ) where
  toFun P := (Real.sqrt (weight n) : ℂ) * (Real.sqrt (weight m) : ℂ) *
    coeff (n.sumElim m) (substitute s T P * kernel (below_finite n).toFinset)
  map_add' P Q := by rw [map_add,add_mul,coeff_add,mul_add]
  map_smul' c P := by
    rw [map_smul,smul_mul_assoc,coeff_smul,smul_eq_mul,RingHom.id_apply,smul_eq_mul,mul_left_comm]

theorem extract_apply (s : ℝ) (T : Finset β) (n m : (β × κ) →₀ ℕ)
    (P : MvPolynomial (Label (↥T) κ) ℂ) :
    extract s T n m P = (Real.sqrt (weight n) : ℂ) * (Real.sqrt (weight m) : ℂ) *
      coeff (n.sumElim m) (substitute s T P * kernel (below_finite n).toFinset) := rfl

namespace Frame
variable [DecidableEq α] [DecidableEq β] [DecidableEq κ] (F : Frame α β)

theorem matrix_mon (T : Finset β) (hT : T ⊆ F.modes)
    (l : List (Label α κ)) (n m : (β × κ) →₀ ℕ) (hn : Covers T n) (hm : Covers T m) :
    gram (basis n) ((F.family κ).W l (basis m)) = extract F.s T n m (F.mon T l) := by
  have hS : ∀ k ≤ n, k ∈ (below_finite n).toFinset :=
    fun _ hk => (below_finite n).mem_toFinset.mpr hk
  rw [basis,basis,gram_smul_left,map_inv₀,Complex.conj_ofReal,map_smul,gram_smul_right,
    F.read_polynomial T hT l n m hn hm _ hS,Grid.read,extract_apply,F.substitute_mon]
  have hz (r : (β × κ) →₀ ℕ) : (Real.sqrt (weight r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos r)).ne'
  have hw (r : (β × κ) →₀ ℕ) : (Real.sqrt (weight r) : ℂ)^2 = (weight r : ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (weight_pos r).le]
  rw [←hw n,←hw m]
  field_simp [hz]

def quantum (J : Finset I) (d : I → ℂ) (l : I → List (Label α κ)) : Op β κ :=
  ∑ i ∈ J, d i • (F.family κ).W (l i)

/-- The exact formula for arbitrary finite sums, with unoccupied waves removed. -/
theorem matrix (T : Finset β) (hT : T ⊆ F.modes)
    (J : Finset I) (d : I → ℂ) (l : I → List (Label α κ))
    (n m : (β × κ) →₀ ℕ) (hn : Covers T n) (hm : Covers T m) :
    gram (basis n) (F.quantum J d l (basis m)) =
      extract F.s T n m (F.classicalSum T J d l) := by
  rw [quantum,gram_sum,classicalSum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.matrix_mon T hT _ n m hn hm,map_smul,smul_eq_mul]

#print axioms matrix_mon
#print axioms matrix
end Frame
#print axioms extract_apply
end ADM.SplitWick.Wave
