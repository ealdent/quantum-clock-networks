import GowdyVolumeGraph

/-! # Controlling the signed-scale Hamiltonian by the positive term

The normalization of the spatial quadrature gives the sharp coefficient
one in P² ≤ C. In particular the linear P term cannot cancel a diverging
uniform lower bound on C for bounded nonzero signed scales.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

theorem P_control (b : ℝ) (x : E) : ‖P A x‖^2 ≤ (⟪x,C A b x⟫_ℂ).re := by
  have hp : ∀ i, ‖A.p i x‖^2 ≤ siteEnergy A b i x := by
    intro i
    unfold siteEnergy
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ZMod N => (1:ℝ))
    (fun i => ‖A.p i x‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    mul_one] at hs
  have ht := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ
    (fun i => A.p i x)) 2).trans hs
  have h := ht.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i) (Nat.cast_nonneg N))
  have hh : spacing N * (N:ℝ) = 2*Real.pi := by
    simpa only [ZMod.card] using spacing_cover N
  rw [P,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,C_inner,← hh]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

theorem physical_control (b : ℝ) (x : fixed A) :
    ‖(physical A).P b x‖^2 ≤ (⟪x,(physical A).C b x⟫_ℂ).re := by
  change ‖((physical A).P b x : E)‖^2 ≤ (⟪(x:E),((physical A).C b x:E)⟫_ℂ).re
  rw [physical_P,physical_C]
  exact P_control A b x.val

/-- The full log-area generator, including the restored scalar term. -/
def full (B : Model E) (k b : ℝ) : E →L[ℂ] E :=
  ham B k b - (3*k/4) • (1 : E →L[ℂ] E)

theorem full_sa (B : Model E) (k b : ℝ) : IsSelfAdjoint (full B k b) :=
  (ham_sa B k b).sub (IsSelfAdjoint.smul (show IsSelfAdjoint (3*k/4) from rfl)
    (show IsSelfAdjoint (1 : E →L[ℂ] E) by rw [IsSelfAdjoint,star_one]))

theorem full_form (B : Model E) {k : ℝ} (hk : k ≠ 0) (b : ℝ) (x : E) :
    k * (⟪x,full B k b x⟫_ℂ).re =
      k * (⟪x,B.P b x⟫_ℂ).re + (⟪x,B.C b x⟫_ℂ).re - 3*k^2/4*‖x‖^2 := by
  have h : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [full,ContinuousLinearMap.sub_apply,ham,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_sub_right,inner_add_right,← Complex.coe_smul,← Complex.coe_smul (3*k/4),
    inner_smul_right,inner_smul_right,Complex.sub_re,Complex.add_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,h]
  field_simp

omit [CompleteSpace E] in
private theorem linear_lower (k : ℝ) (x y : E) :
    -(k^2 * ‖x‖^2 + ‖y‖^2)/2 ≤ k * (⟪x,y⟫_ℂ).re := by
  have h := (Complex.abs_re_le_norm ⟪x,y⟫_ℂ).trans (norm_inner_le_norm x y)
  have he := mul_le_mul_of_nonneg_left h (abs_nonneg k)
  rw [← abs_mul] at he
  have hn := (abs_le.mp he).1
  have hz := sq_nonneg (|k| * ‖x‖ - ‖y‖)
  rw [sub_sq,mul_pow,sq_abs] at hz
  linarith only [hn,hz]

theorem full_lower (B : Model E) {k : ℝ} (hk : k ≠ 0) (b : ℝ) (x : E)
    (h : ‖B.P b x‖^2 ≤ (⟪x,B.C b x⟫_ℂ).re) :
    (⟪x,B.C b x⟫_ℂ).re/2 - 5*k^2/4 * ‖x‖^2 ≤ k * (⟪x,full B k b x⟫_ℂ).re := by
  rw [full_form B hk]
  linarith only [h,linear_lower k x (B.P b x)]

theorem physical_full_lower {k : ℝ} (hk : k ≠ 0) (b : ℝ) (x : fixed A) :
    (⟪x,(physical A).C b x⟫_ℂ).re/2 - 5*k^2/4 * ‖x‖^2 ≤
      k * (⟪x,full (physical A) k b x⟫_ℂ).re :=
  full_lower (physical A) hk b x (physical_control A b x)


omit [CompleteSpace E] in
theorem norm_of_signed_bound {k K D : ℝ} (hK : 0 < K) (hk : |k| ≤ K) (x y : E)
    (h : K*D * ‖x‖^2 ≤ k * (⟪x,y⟫_ℂ).re) : D*‖x‖ ≤ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have ht := (le_abs_self (k * (⟪x,y⟫_ℂ).re)).trans_eq (abs_mul _ _)
  have he := mul_le_mul hk ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y))
    (abs_nonneg _) hK.le
  apply (mul_le_mul_iff_right₀ (mul_pos hK (norm_pos_iff.mpr hx))).mp
  linarith only [h.trans (ht.trans he)]

#print axioms P_control
#print axioms physical_control
#print axioms full
#print axioms full_sa
#print axioms full_form
#print axioms full_lower
#print axioms physical_full_lower
#print axioms norm_of_signed_bound

end ADM.Gowdy.VolumeGraph
