import GowdyVolumeGramBase

/-! # Positive kernel for the interaction part of the time derivative

The signed reciprocal is included in each leg. At nonzero momenta
the difference of the two momenta then factors out exactly.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGram
open History Filter MeasureTheory Set VolumeProp VolumeGraph VolumeSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A)
variable {s h t u k l D : ℝ}


def leg (t k : ℝ) : fixed A :=
  (k⁻¹ : ℝ) • (VolumeChart.canonical (physical A)).B t (wave A v t k)

def J (t k l : ℝ) : ℂ := ⟪leg A v t k,leg A v t l⟫_ℂ

theorem leg_continuous (k : ℝ) : Continuous (fun t => leg A v t k) := by
  have hc : Continuous (fun t => wave A v t k) := continuous_iff_continuousAt.mpr fun t =>
    (VolumeProp.derivative (physical A) k 0 t v).continuousAt
  exact continuous_const.smul ((VolumeChart.canonical (physical A)).cont.clm_apply hc)

theorem J_continuous (k l : ℝ) : Continuous (fun t => J A v t k l) :=
  (leg_continuous A v k).inner (leg_continuous A v l)

theorem J_gram {ι : Type*} (t : ℝ) (F : Finset ι) (p : ι → ℝ) (w : ι → ℂ) :
    (∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * J A v t (p i) (p j)) =
      ((‖∑ i ∈ F, w i • leg A v t (p i)‖^2 : ℝ) : ℂ) :=
  gram_sum F (fun i => leg A v t (p i)) w

theorem J_eq (t k l : ℝ) :
    J A v t k l = ((k⁻¹*l⁻¹ : ℝ) : ℂ) *
      ⟪wave A v t k,(physical A).C t (wave A v t l)⟫_ℂ := by
  rw [J,leg,leg,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,← ContinuousLinearMap.adjoint_inner_right,
    VolumeChart.Factor.square_apply,Complex.ofReal_mul,mul_assoc]

theorem derivative_J (t : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) :
    HasDerivAt (fun b => K A v b k l)
      (Complex.I * ((l-k : ℝ) : ℂ) * J A v t k l) t := by
  have he : k⁻¹-l⁻¹ = (l-k) * (k⁻¹*l⁻¹) := by field_simp
  refine (VolumeGram.derivative A v t k l).congr_deriv ?_
  rw [J_eq,he,Complex.ofReal_mul]
  ring

theorem leg_sq (t k : ℝ) :
    ‖leg A v t k‖^2 = (k⁻¹)^2 *
      (⟪wave A v t k,(physical A).C t (wave A v t k)⟫_ℂ).re := by
  have he : ‖leg A v t k‖^2 = (J A v t k k).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [he,J_eq,Complex.re_ofReal_mul,sq]

theorem leg_bound (hh : 0 ≤ h) (ht : t ≤ h) (hD : 0 ≤ D)
    (hs : 0 < s) (hk : s ≤ k) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    ‖leg A v t k‖ ≤ Real.sqrt (ceiling D h) := by
  apply Real.le_sqrt_of_sq_le
  rw [leg_sq]
  refine (mul_le_mul_of_nonneg_left (wave_bound A hh ht hD hs hk v hn hi)
    (sq_nonneg (k⁻¹))).trans_eq ?_
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ (hs.trans_le hk).ne',hn,one_pow,mul_one,one_mul]

theorem J_bound (hh : 0 ≤ h) (ht : t ≤ h) (hD : 0 ≤ D)
    (hs : 0 < s) (hk : s ≤ k) (hl : s ≤ l) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) : ‖J A v t k l‖ ≤ ceiling D h := by
  rw [J]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul
    (leg_bound A v hh ht hD hs hk hn hi) (leg_bound A v hh ht hD hs hl hn hi)
    (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (ceiling_pos hD h).le))


#print axioms leg
#print axioms J
#print axioms leg_continuous
#print axioms J_continuous
#print axioms J_gram
#print axioms J_eq
#print axioms derivative_J
#print axioms leg_sq
#print axioms leg_bound
#print axioms J_bound
end ADM.Gowdy.VolumeGram
