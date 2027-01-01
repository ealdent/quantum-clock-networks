import GowdyVolumePropSlope

/-! # Strong Schrödinger derivative on the reciprocal-scale domain

Write x(k)=k z(k) with z square-integrable. Unitarity preserves this
factorization. The derivative is an ordinary strong derivative on the full
direct integral, with no lower bound on the support of |k|.
-/
noncomputable section
namespace ADM.Gowdy.VolumeProp
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Model E)

theorem domain_preserved (a b : ℝ) {x z : Kin E}
    (hz : ∀ᵐ k : ℝ ∂volume, (k:ℂ) • z k = x k) :
    ∀ᵐ k : ℝ ∂volume,
      (k:ℂ) • ((dynamics A).U a b z) k = ((dynamics A).U a b x) k := by
  filter_upwards [hz,dynamics_ae A a b z,dynamics_ae A a b x] with k h hz' hx'
  rw [hz',hx',← h,map_smul]

theorem fibre_derivative {k : ℝ} (hk : k ≠ 0) (a b : ℝ) {x z : E}
    (hz : (k:ℂ) • z = x) :
    HasDerivAt (fun t => U A k a t x)
      ((-Complex.I) • (A.P b (U A k a b x) + A.C b (U A k a b z))) b := by
  refine (derivative A k a b x).congr_deriv ?_
  have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    Complex.ofReal_inv,← hz,map_smul,map_smul,map_smul,inv_smul_smul₀ hn]

private theorem kin_rate_ae (a b : ℝ) (x z : Kin E) :
    ⇑((-Complex.I) • ((A.P b).compLp ((dynamics A).U a b x) +
      (A.C b).compLp ((dynamics A).U a b z))) =ᵐ[volume] fun k =>
      (-Complex.I) • (A.P b (U A k a b (x k)) + A.C b (U A k a b (z k))) := by
  let y := (dynamics A).U a b x
  let w := (dynamics A).U a b z
  filter_upwards [Lp.coeFn_smul (-Complex.I) ((A.P b).compLp y + (A.C b).compLp w),
    Lp.coeFn_add ((A.P b).compLp y) ((A.C b).compLp w),(A.P b).coeFn_compLp' y,
    (A.C b).coeFn_compLp' w,dynamics_ae A a b x,dynamics_ae A a b z]
    with k hs ha hp hc hx hz
  dsimp only [y,w] at hs ha hp hc
  rw [hs,Pi.smul_apply,ha,Pi.add_apply,hp,hc,hx,hz]

theorem dynamics_derivative (a b : ℝ) {x z : Kin E}
    (hz : ∀ᵐ k : ℝ ∂volume, (k:ℂ) • z k = x k) :
    HasDerivAt (fun t => (dynamics A).U a t x)
      ((-Complex.I) • ((A.P b).compLp ((dynamics A).U a b x) +
        (A.C b).compLp ((dynamics A).U a b z))) b := by
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := b-1) (b := b+1)).exists_bound_of_continuousOn
    A.P_cont.continuousOn
  obtain ⟨d,hd⟩ := (isCompact_Icc (a := b-1) (b := b+1)).exists_bound_of_continuousOn
    A.C_cont.continuousOn
  let B (k : ℝ) := c * ‖x k‖ + d * ‖z k‖
  have hm : MemLp B 2 (volume : Measure ℝ) :=
    ((Lp.memLp x).norm.const_mul c).add ((Lp.memLp z).norm.const_mul d)
  have hi : Integrable (fun k => B k ^ 2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  let w (t k : ℝ) := (-Complex.I) • (A.P t (U A k a t (x k)) + A.C t (U A k a t (z k)))
  refine derivative_of_dominated (f := fun t k => U A k a t (x k)) (w := w)
    (fun t => dynamics_ae A a t x) (kin_rate_ae A a b x z) ?_ hi ?_
  · have h₀ : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h₀,hz] with k hk h
    exact fun t => fibre_derivative A hk a t h
  · refine ae_of_all _ fun k t ht => ?_
    dsimp only [w,B]
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add ((A.P t).le_of_opNorm_le (hc t ht) _)
      ((A.C t).le_of_opNorm_le (hd t ht) _)).trans_eq (by
        rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map])

theorem dynamics_schrodinger (a b : ℝ) {x z : Kin E}
    (hz : ∀ᵐ k : ℝ ∂volume, (k:ℂ) • z k = x k) :
    Complex.I • deriv (fun t => (dynamics A).U a t x) b =
      (A.P b).compLp ((dynamics A).U a b x) + (A.C b).compLp ((dynamics A).U a b z) := by
  rw [(dynamics_derivative A a b hz).deriv,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

#print axioms domain_preserved
#print axioms fibre_derivative
#print axioms dynamics_derivative
#print axioms dynamics_schrodinger

end ADM.Gowdy.VolumeProp
