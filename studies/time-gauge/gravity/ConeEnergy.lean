import ConeEnergyFlux
import ConeEnergyComparison

/-! # A posteriori energy estimates on finite backward cones

The terminal interval has center x₀ and radius R. At time t its
backward cone has radius R+b(V−t), with b an upper bound on the
local propagation speed √A. Both boundary contributions are controlled.
-/
noncomputable section
namespace ADM.Cone.Energy
open MeasureTheory Set Filter KG
open scoped Interval Topology RealInnerProductSpace
set_option maxHeartbeats 840000

variable {m b V t δ : ℝ} {A : ℝ → ℝ} {L : Scalar} {w F : Field}

def swept (f : Scalar) (x₀ R b V t : ℝ) := slab f x₀ (R + b*(V-t)) t

theorem swept_cont {f : Scalar} (hf : Continuous f) (x₀ R b V : ℝ) :
    Continuous (swept f x₀ R b V) := by
  unfold swept slab
  exact moving_cont hf (by fun_prop) (by fun_prop)

theorem swept_deriv (h : Control m b V A L w F) (x₀ R t : ℝ) :
    HasDerivAt (swept (density A L w) x₀ R b V)
      (swept (slope A L w) x₀ R b V t +
        -b * density A L w (t,x₀+(R+b*(V-t))) -
        b * density A L w (t,x₀-(R+b*(V-t)))) t := by
  have hr : HasDerivAt (fun u => R+b*(V-u)) (-b) t := by
    simpa only [mul_neg, mul_one] using
      (((hasDerivAt_id' t).const_sub V).const_mul b).const_add R
  have hl := hr.const_sub x₀
  rw [neg_neg] at hl
  exact moving_real h.density_cont h.slope_cont h.density_deriv hl (hr.const_add x₀)

theorem radius_nonneg (hb : 0 ≤ b) {R : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc 1 V) :
    0 ≤ R + b*(V-t) := add_nonneg hR (mul_nonneg hb (sub_nonneg.mpr ht.2))

/-- Differential inequality for the actual energy over the moving interval. -/
theorem cone_deriv_le (h : Control m b V A L w F) (x₀ R : ℝ) (hR : 0 ≤ R)
    (hδ : 0 < δ) (ht : t ∈ Icc 1 V) :
    deriv (swept (density A L w) x₀ R b V) t ≤
      δ * swept (density A L w) x₀ R b V t + δ⁻¹ * swept (square F) x₀ R b V t := by
  have hr := radius_nonneg h.speed hR ht
  have h₁ := (abs_le.mp (h.flux_bound ht (x₀+(R+b*(V-t))))).2
  have h₂ := (abs_le.mp (h.flux_bound ht (x₀-(R+b*(V-t))))).1
  rw [(swept_deriv h x₀ R t).deriv]
  unfold swept
  linarith only [h₁, h₂, h.slope_slab ht hδ x₀ _ hr]

/-- A free rate δ trades amplification against the forcing term. -/
theorem cone_energy (h : Control m b V A L w F) (x₀ R : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    slab (density A L w) x₀ R V ≤ Real.exp (δ*(V-1)) *
      (slab (density A L w) x₀ (R+b*(V-1)) 1 +
        δ⁻¹ * ∫ t in (1:ℝ)..V, slab (square F) x₀ (R+b*(V-t)) t) := by
  have hi : Differentiable ℝ (swept (density A L w) x₀ R b V) :=
    fun t => (swept_deriv h x₀ R t).differentiableAt
  have hs := swept_cont (square_cont h.contF) x₀ R b V
  have he := compare_energy h.time hδ hi hs
    (fun t ht => square_nonneg F x₀ _ t (radius_nonneg h.speed hR ht))
    (fun _ ht => cone_deriv_le h x₀ R hR hδ ht)
  simpa only [swept, sub_self, mul_zero, add_zero] using he

theorem cone_weighted (h : Control m b V A L w F) (x₀ R : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    m^2 * slab (square w) x₀ R V ≤ Real.exp (δ*(V-1)) *
      (slab (density A L w) x₀ (R+b*(V-1)) 1 +
        δ⁻¹ * ∫ t in (1:ℝ)..V, slab (square F) x₀ (R+b*(V-t)) t) :=
  (h.mass_slab (right_mem_Icc.mpr h.time) x₀ R hR).trans (cone_energy h x₀ R hR hδ)

theorem cone_bound (h : Control m b V A L w F) (x₀ R : ℝ) (hR : 0 ≤ R) :
    m^2 * slab (square w) x₀ R V ≤ Real.exp (V-1) *
      (slab (density A L w) x₀ (R+b*(V-1)) 1 +
        ∫ t in (1:ℝ)..V, slab (square F) x₀ (R+b*(V-t)) t) := by
  simpa only [one_mul, inv_one] using cone_weighted h x₀ R hR (δ := 1) one_pos

/-- Taking δ = 1/V bounds the amplification of the initial error
uniformly in the length of the time interval. -/
theorem cone_linear (h : Control m b V A L w F) (x₀ R : ℝ) (hR : 0 ≤ R) :
    m^2 * slab (square w) x₀ R V ≤ Real.exp 1 *
      (slab (density A L w) x₀ (R+b*(V-1)) 1 +
        V * ∫ t in (1:ℝ)..V, slab (square F) x₀ (R+b*(V-t)) t) := by
  have hV : 0 < V := zero_lt_one.trans_le h.time
  have hw := cone_weighted h x₀ R hR (inv_pos.mpr hV)
  rw [inv_inv] at hw
  apply hw.trans
  apply mul_le_mul_of_nonneg_right
  · rw [Real.exp_le_exp, inv_mul_le_iff₀ hV]
    linarith
  · have hi := left_mem_Icc.mpr h.time
    have hs := radius_nonneg h.speed hR hi
    have he := le_trans (mul_nonneg (sq_nonneg m) (square_nonneg w x₀ _ 1 hs))
      (h.mass_slab hi x₀ _ hs)
    exact add_nonneg he (mul_nonneg hV.le (intervalIntegral.integral_nonneg h.time
      (fun t ht => square_nonneg F x₀ _ t (radius_nonneg h.speed hR ht))))

#print axioms swept_deriv
#print axioms cone_deriv_le
#print axioms cone_energy
#print axioms cone_weighted
#print axioms cone_bound
#print axioms cone_linear
end ADM.Cone.Energy
