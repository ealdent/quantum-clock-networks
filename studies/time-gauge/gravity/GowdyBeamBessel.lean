import GowdyBeamCharge

/-! # A charge variance estimate from finite Bessel sums and phase derivatives -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
variable {B : Prescription} {k d r : ℝ} {i n : ℕ}

theorem phase_slope (w : ℝ) (p q : ℝ) (c : ℂ) :
    Tendsto (fun δ : ℝ => ‖δ⁻¹ • ((w:ℂ) * ((phase (q * Real.sin δ) - phase (p*δ)) * c))‖^2)
      (𝓝[≠] 0) (𝓝 (w^2 * (‖c‖^2 * (p-q)^2))) := by
  have h1 : HasDerivAt (fun u => phase (q*Real.sin u)) ((q:ℂ)*Complex.I) 0 := by
    simpa [phase] using ((((Real.hasDerivAt_sin 0).const_mul q).ofReal_comp).mul_const
      Complex.I).cexp
  have h2 : HasDerivAt (fun u => phase (p*u)) ((p:ℂ)*Complex.I) (0:ℝ) := by
    simpa [phase] using (((((hasDerivAt_id' (0:ℝ)).const_mul p).ofReal_comp).mul_const
      Complex.I).cexp)
  have h0 := ((((h1.sub h2).mul_const c).const_mul (w:ℂ)))
  have he := (hasDerivAt_iff_tendsto_slope.mp h0).norm.pow 2
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,
    mul_pow,sq_abs,sq_abs,sub_sq_comm q p,mul_comm ((p-q)^2)] at he
  refine he.congr' (Eventually.of_forall fun u => ?_)
  simp [slope_def_module]

def chargeAt (i : ℕ) (z : Balanced) := Circular.charge (z.val i)

theorem charge_finite (H : Strict B) (hk : 0 < k) (hd : d^2 = 1)
    (hi : (data n r).val i = launch k d r) (t : Time) (F : Finset Balanced) :
    weight n r^2 * (∑ z ∈ F, ‖⟪H.eigenbasis z,flying n r t⟫_ℂ‖^2 *
      (chargeAt i z - (-d*r^2/k))^2) ≤ ‖avgMap‖^2 * density k r := by
  let q := -d*r^2/k
  have h : Tendsto (fun δ : ℝ => ∑ z ∈ F, ‖δ⁻¹ • ⟪H.eigenbasis z,jump n r t i q δ⟫_ℂ‖^2)
      (𝓝[≠] 0) (𝓝 (∑ z ∈ F, weight n r^2 *
        (‖⟪H.eigenbasis z,flying n r t⟫_ℂ‖^2 * (chargeAt i z - q)^2))) := by
    simp only [jump_coeff]
    exact tendsto_finset_sum F fun _ _ => phase_slope _ _ _ _
  rw [Finset.mul_sum]
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hn : δ ≠ 0 := hδ
  simp only [norm_smul,mul_pow,norm_inv,Real.norm_eq_abs,sq_abs,inv_pow,← Finset.mul_sum]
  have he := Coordinates.norm_sq H.eigenbasis (jump n r t i q δ)
  have hf := he.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
  rw [he.tsum_eq] at hf
  rw [inv_mul_le_iff₀ (sq_pos_of_ne_zero hn),mul_comm (δ^2)]
  exact hf.trans (jump_norm hk hd hi t δ)

#print axioms phase_slope
#print axioms charge_finite

end ADM.Gowdy.Beam
