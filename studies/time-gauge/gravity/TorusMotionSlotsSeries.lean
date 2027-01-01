import TorusMotionSlots
import TorusMotionComplement

/-! # Simultaneous bounds on all transverse Fourier coefficients -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball frame)
open LatticeAtlas (envelope coefficient Sequence synthesis)
open TensorForm (Index K_pos K_ge_one)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 880000

variable {s c K : ℝ} {u : Atlas s c} {d : TorusAtlas.State}

namespace Slots

/-- Inverse of the positive flat Laplacian on the mean-free TT sector. -/
def green (p : Sequence) : Sequence :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => p i / TensorForm.K i ^ 2) ‖p‖ (by
      intro i
      rw [norm_div,Real.norm_eq_abs (TensorForm.K i ^ 2),abs_of_nonneg (sq_nonneg _)]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ (K_ge_one i))).trans
        (p.norm_coe_le_norm i))

theorem green_coeff (p : Sequence) (i : Index) :
    coefficient (green p) i = coefficient p i / TensorForm.K i ^ 2 := by
  change envelope i * (p i / TensorForm.K i ^ 2) = envelope i * p i / TensorForm.K i ^ 2
  ring

def test (p : Sequence) : Tensor R := frame (0,green p)

theorem test_norm (p : Sequence) :
    HasSum (fun i => (coefficient p i / TensorForm.K i)^2) (G (test p)^2) := by
  rw [G_sq,TorusStaticCurv.energy_pair,test]
  refine (Osgood.modalSlope_hasSum (0,green p)).congr_fun fun i => ?_
  rw [green_coeff]
  have hi := K_pos i
  field_simp

theorem test_mass (p : Sequence) : M (test p) ≤ G (test p) :=
  M_waveQ_le_G (0,(0,green p),0)

theorem test_pair (hd : Ball s u.t d) :
    avg (pair (test d.2.2.2) (waveP u d)) =
      exp (-(2*d.1)) * G (test d.2.2.2)^2 := by
  have h := TorusAtlas.Project.expansion_pair (synthesis (green d.2.2.2)) (waveP u d)
  conv_lhs => rw [test,TorusAtlas.frame_apply,TorusModuli.uniform_zero,zero_add]
  refine h.unique (((test_norm d.2.2.2).mul_left (exp (-(2*d.1)))).congr_fun ?_)
  intro i
  rw [TorusAtlas.Project.readout,waveP_slot hd,green_coeff]
  ring

theorem test_bound (hb : Absorbed u d K) (hk : 0 < K) (hd : Ball s u.t d) :
    exp (-(2*d.1)) * G (test d.2.2.2) ≤ 2*K * sqrt (excess u d) := by
  let p := d.2.2.2
  have h := hb.weak (test d.2.2.2)
  rw [test_pair hd,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),H1] at h
  have hg := G_nonneg (test p)
  rcases hg.eq_or_lt with h₀|h₀
  · change exp (-(2*d.1)) * G (test p) ≤ _
    rw [← h₀,mul_zero]
    positivity
  apply (mul_le_mul_iff_left₀ h₀).mp
  rw [sq] at h
  calc
    _ = exp (-(2*d.1)) * (G (test p) * G (test p)) := mul_assoc _ _ _
    _ ≤ K * (M (test p) + G (test p)) * sqrt (excess u d) := h
    _ ≤ K * (G (test p) + G (test p)) * sqrt (excess u d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (test_mass p) _) hk.le) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Slots

/-- The analytic envelope is included in the physical Fourier coefficients.
The same estimate controls the entire infinite tower, with no factor for
the number of modes. -/
theorem Absorbed.series (hb : Absorbed u d K) (hk : 0 < K) (hd : Ball s u.t d) :
    ∃ A B : ℝ,
      HasSum (fun i => (TensorForm.K i * coefficient d.2.1.2 i)^2) A ∧
      HasSum (fun i => (coefficient d.2.2.2 i / TensorForm.K i)^2) B ∧
      A ≤ K^2 * excess u d ∧
      exp (-(2*d.1))^2 * B ≤ (2*K)^2 * excess u d := by
  refine ⟨G (waveQ d)^2,_,?_,Slots.test_norm d.2.2.2,?_,?_⟩
  · rw [G_sq,TorusStaticCurv.energy_pair]
    exact Osgood.modalSlope_hasSum (high d.2.1)
  · simpa only [mul_pow,Real.sq_sqrt hb.pos] using
      pow_le_pow_left₀ (G_nonneg _) hb.gradient 2
  · simpa only [mul_pow,Real.sq_sqrt hb.pos] using
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (G_nonneg _)) (Slots.test_bound hb hk hd) 2

#print axioms Slots.green_coeff
#print axioms Slots.test_norm
#print axioms Slots.test_mass
#print axioms Slots.test_pair
#print axioms Slots.test_bound
#print axioms Absorbed.series
end ADM.Quantum.Motion
