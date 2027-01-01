import ConeWKBResidual

/-! # Applying the moving cone estimate to the exact error -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Set Energy MeasureTheory Filter
open scoped Interval
set_option maxHeartbeats 960000

variable {c k T M V t R : ℝ} {f : Field} {J K : ℝ → ℝ}

theorem Envelope.control (h : Envelope c k T f) (hm : 0 < M) (hc : c ≠ 0)
    (hV : V ∈ Icc 1 T) :
    Control |M*c| (speed M) V (safeA (speed M)) (safeL (M*c) (coupling M k))
      (difference M c k f) (source M c f) := by
  have hv := speed_pos hm
  have hq := coupling_nonneg hm k
  refine ⟨safeA_c1 _,safeL_c1 _ _,h.difference_c2 hm,h.source_cont M,
    abs_pos.mpr (mul_ne_zero hm.ne' hc),hv.le,hV.1,?_,?_,?_,?_,?_,?_⟩
  · intro u _
    have hs := safe_pos u
    unfold safeA A
    positivity
  · intro u hu
    rw [safeA,safe_one hu.1,A]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hu.1)
  · intro u _ x
    rw [sq_abs,safeL,L]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))
  · exact fun _ hu => safeA_dec _ hu.1
  · exact fun _ hu x => safeL_dec _ hq hu.1 x
  · intro u hu x
    have he := h.error_residual hm ⟨hu.1,hu.2.trans hV.2⟩ x
    simp only [safeL,safeA,safe_one hu.1]
    unfold wdw at he
    linear_combination he

theorem Bounds.nonnegJ (b : Bounds T f J K) (x : ℝ) : 0 ≤ J x :=
  (sq_nonneg _).trans (b.initial x)

theorem Bounds.nonnegK (b : Bounds T f J K) (hT : 1 ≤ T) (x : ℝ) : 0 ≤ K x :=
  (sq_nonneg _).trans (b.forcing 1 (left_mem_Icc.mpr hT) x)

theorem Bounds.budget_nonneg (b : Bounds T f J K) (hT : 1 ≤ T) : 0 ≤ budget T J K :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg (integral_nonneg b.nonnegJ)
    (mul_nonneg (mul_nonneg (zero_le_one.trans hT) (sub_nonneg.mpr hT))
      (integral_nonneg (b.nonnegK hT))))

theorem slab_majorant {u : Scalar} (hu : Continuous u) (hJ : Integrable J)
    (hn : ∀ x, 0 ≤ J x) (h : ∀ x, u (t,x) ≤ J x) (y : ℝ) (hR : 0 ≤ R) :
    slab u y R t ≤ ∫ x, J x := by
  have hr : y-R ≤ y+R := by linarith
  refine le_trans (b := ∫ x in y-R..y+R, J x) ?_ ?_
  · exact intervalIntegral.integral_mono_on hr
      ((at_time hu t).intervalIntegrable _ _) hJ.intervalIntegrable (fun x _ => h x)
  · rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_le_integral hJ (Eventually.of_forall hn)

theorem Envelope.swept_estimate (h : Envelope c k T f) (b : Bounds T f J K)
    (hm : 0 < M) (hV : V ∈ Icc 1 T) (y : ℝ) (hR : 0 ≤ R) :
    (∫ u in (1:ℝ)..V, slab (square (source M c f)) y (R+speed M*(V-u)) u) ≤
      (V-1)*(∫ x, K x) := by
  have hs := square_cont (h.source_cont M)
  have he := swept_cont hs y R (speed M) V
  refine le_trans (b := ∫ _ in (1:ℝ)..V, (∫ x, K x)) ?_ ?_
  · apply intervalIntegral.integral_mono_on hV.1 (he.intervalIntegrable _ _)
      intervalIntegrable_const
    intro u hu
    refine slab_majorant hs b.integrableK (b.nonnegK (hV.1.trans hV.2)) ?_ y
      (radius_nonneg (speed_pos hm).le hR hu)
    intro x
    rw [square, source_norm M c f hu.1]
    exact b.forcing u ⟨hu.1,hu.2.trans hV.2⟩ x
  · rw [intervalIntegral.integral_const, smul_eq_mul]

theorem Envelope.local_bound (h : Envelope c k T f) (b : Bounds T f J K)
    (hm : 0 < M) (hc : c ≠ 0) (hV : V ∈ Icc 1 T) (y : ℝ) (hR : 0 ≤ R) :
    (M*c)^2 * (∫ x in y-R..y+R, ‖error M c k f V x‖^2) ≤ budget T J K := by
  have hC := h.control hm hc hV
  have h₁ := slab_majorant hC.density_cont b.integrableJ b.nonnegJ
    (fun x => (h.initial_density hm _ _ x).trans_le (b.initial x)) y
    (radius_nonneg hC.speed hR (left_mem_Icc.mpr hV.1))
  have h₂ := h.swept_estimate b hm hV y hR
  have hw := cone_linear hC y R hR
  rw [sq_abs,slab] at hw
  simp only [square, difference_eq _ _ _ _ hV.1] at hw
  refine hw.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ ?_) (Real.exp_pos _).le)
  have hV' : 0 ≤ V := zero_le_one.trans hV.1
  have hT : 1 ≤ T := hV.1.trans hV.2
  have hk : 0 ≤ ∫ x, K x := integral_nonneg (b.nonnegK hT)
  refine (mul_le_mul_of_nonneg_left h₂ hV').trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hV.2 (sub_le_sub_right hV.2 1) (sub_nonneg.mpr hV.1) (zero_le_one.trans hT)) hk

#print axioms Envelope.control
#print axioms Envelope.swept_estimate
#print axioms Envelope.local_bound
end ADM.Cone.Volume.WKB
