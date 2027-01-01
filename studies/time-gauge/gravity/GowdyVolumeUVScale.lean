import GowdyVolumeUVScaleBase

/-! # The geometric one-form and residual constraint in scaled variables -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Back Cross.VolumeMovingForm
open scoped Interval
variable {α : Type} [Fintype α]

/-- A tangent vector in a finite trigonometric subspace, with arbitrary
variations of both global geometric coordinates. -/
theorem adm_modes (K : Cutoff α) (k dG : ℝ) (p dq : Index α → ℝ) (q : ℝ → Index α → ℝ)
    {a db : ℝ} {b : ℝ → ℝ} (hb : HasDerivAt b db a)
    (hq : ∀ i, HasDerivAt (fun t => q t i) (dq i) a) :
    (∫ x in (0:ℝ)..Back.period, K.frame.series p x * K.frame.series dq x) - k*dG -
      (-3*k/4 + 2*π/k * (∫ x in (0:ℝ)..Back.period, kinetic (K.frame.series (q a) x)
      (K.frame.series p x) 0 + exp (b a) ^ 2 * gradient (K.frame.series (q a) x)
      (deriv (K.frame.series (q a)) x) 0)) * db =
    (∑ i, pNew (K.freq i) (b a) (p i) *
      deriv (fun t => qNew (K.freq i) (b t) (q t i)) a) - k*dG -
      (-3*k/4 + ∑ i, scaled k (b a) (K.freq i)
        (qNew (K.freq i) (b a) (q a i)) (pNew (K.freq i) (b a) (p i))) * db := by
  rw [symplectic,polarization]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => one_form k (K.freq i) (p i) hb (hq i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h
  linarith only [h]

theorem translation (b : ℝ) (K : Cutoff α) (q p : Index α → ℝ) :
    (∫ x in (0:ℝ)..Back.period, K.frame.series p x * deriv (K.frame.series q) x) =
      ∑ j, (K.k j : ℝ) *
        (qNew (K.k j) b (q (some (j,true))) * pNew (K.k j) b (p (some (j,false))) -
         qNew (K.k j) b (q (some (j,false))) * pNew (K.k j) b (p (some (j,true)))) := by
  simp only [fun x => (spatial_derivative K q x).deriv,angular]
  rw [symplectic,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Back.Frame.rotate,Cutoff.frame,Cutoff.partner,Equiv.coe_fn_mk,
    Cutoff.swap,Cutoff.weight,zero_mul,mul_zero,zero_add,Fintype.sum_bool,smul_eq_mul,Bool.not_true,Bool.not_false]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms adm_modes
#print axioms translation

end ADM.Gowdy.VolumeUV.Scale
