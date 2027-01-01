import GowdyVolumeMoving
import GowdyVolumeSubtract
import GowdyVolumeGraphProjection

/-! # Configurationwise modulus and nonzero cyclic projection

The modulus has the same Hilbert norm. A nonzero modulus has strictly
positive overlap with the constant vector, so its cyclic projection
cannot vanish. No transitivity of the action is needed. -/

noncomputable section
namespace ADM.Gowdy.VolumeMin
open VolumeProp VolumeGraph VolumeRotor VolumeSubtract
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

section Wave

variable {ι : Type} [Fintype ι]

def modulus (x : Wave ι) : Wave ι :=
  WithLp.toLp 2 fun c => (‖x c‖ : ℂ)

omit [Fintype ι] in
theorem modulus_apply (x : Wave ι) (c : ι) : modulus x c = (‖x c‖ : ℂ) := rfl

omit [Fintype ι] in
theorem modulus_point (x : Wave ι) (c : ι) : ‖modulus x c‖ = ‖x c‖ := by
  rw [modulus_apply,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

theorem modulus_norm (x : Wave ι) : ‖modulus x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (·^2) (modulus_point x i)

omit [Fintype ι] in
theorem modulus_difference (x : Wave ι) (a b : ι) :
    ‖modulus x a - modulus x b‖ ≤ ‖x a - x b‖ := by
  rw [modulus_apply,modulus_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

theorem uniform_positive {x : Wave ι} (hx : x ≠ 0) :
    0 < (⟪modulus x,uniform ι⟫_ℂ).re := by
  have hp : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (by ext i; exact h i)
  obtain ⟨i,hi⟩ := hp
  simp only [PiLp.inner_apply,RCLike.inner_apply,uniform_apply,modulus_apply,one_mul,
    Complex.conj_ofReal,Complex.re_sum,Complex.ofReal_re]
  exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
    ⟨i,Finset.mem_univ _,norm_pos_iff.mpr hi⟩

end Wave

variable {N m : ℕ} [NeZero N] [NeZero m]

theorem average_ne_zero (A : Lattice N (Space N m))
    (hu : uniform (Config N m) ∈ fixed A) {x : Space N m} (hx : x ≠ 0) :
    VolumeGraph.average A (modulus x) ≠ 0 := by
  intro he
  have hp := uniform_positive hx
  rw [← average_inner A hu,he,inner_zero_left,Complex.zero_re] at hp
  exact lt_irrefl _ hp

#print axioms modulus
#print axioms modulus_apply
#print axioms modulus_point
#print axioms modulus_norm
#print axioms modulus_difference
#print axioms uniform_positive
#print axioms average_ne_zero

end ADM.Gowdy.VolumeMin
