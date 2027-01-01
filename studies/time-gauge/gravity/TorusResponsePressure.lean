import TorusResponseStencil
import TorusResponseExpansion
import LatticeShearMode

/-! # The homogeneous shear coefficient of the exact scale Hamiltonian

Subtracting the ray with zero momentum removes all spatial curvature terms.
Using opposite metric perturbations then isolates the first metric variation.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open LatticeLift LatticeReduced
open LatticeCharge (Site)
open EinsteinKinetic (MatJet)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000

variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)

open LatticeShear (bending)

theorem Chart.kinetic_limit (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    Tendsto (fun t : ℝ => (u.H (ray r x p t) - u.H (ray r x 0 t) -
        t^2*(Real.exp r * avg (pair (dual r (field p)) (dual r (field p))))) / t^3)
      (𝓝[≠] 0) (𝓝 (Real.exp r * kineticCubic (field x) (dual r (field p)))) := by
  have hl := (u.cubic_limit h x p).sub (u.cubic_limit h x 0)
  have hc : cubic r (field x) (field p) - cubic r (field x) (field (0 : Coord S)) =
      Real.exp r * kineticCubic (field x) (dual r (field p)) := by
    rw [cubic,cubic,field_zero,show dual r 0 = 0 by rw [dual,smul_zero],
      show kineticCubic (field x) 0 = 0 by rw [kineticCubic,zero_pair,map_zero]]
    ring
  rw [hc] at hl
  refine hl.congr (fun t => ?_)
  rw [quadratic,quadratic,field_zero,show dual r 0 = 0 by rw [dual,smul_zero],zero_pair,map_zero]
  ring

private theorem kinetic_eq {k : Tensor R} (hk : Transverse k) (a : Tensor R) :
    kineticCubic a k = avg (bending a k) := by
  rw [kineticCubic,pair_add,pair_act_right k a k,pair_act k k a,sym_transpose hk.sym,
      bending,hk.trace,zero_mul,sub_zero,← two_mul,pair_comm (act k k) a]

private theorem kinetic_opposite (x p : Coord S) (r : ℝ) :
    kineticCubic (field (-x)) (dual r (field p)) =
      -kineticCubic (field x) (dual r (field p)) := by
  have e : field (-x) = -field x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← field_add,neg_add_cancel,field_zero]
  have hk : Transverse (dual r (field p)) := (field_trig p).scale _
  rw [kinetic_eq hk,kinetic_eq hk,e,bending,bending,hk.trace,zero_mul,zero_mul,
    sub_zero,sub_zero,pair_comm (-field x),← zero_sub (field x),pair_sub,pair_zero,zero_sub,
    pair_comm (field x),two_mul,two_mul,← neg_add,map_neg]

private theorem base_fderiv {H : Input S → ℝ} {d z : Input S}
    (h : DifferentiableAt ℝ H (d + z)) :
    fderiv ℝ (fun y => H (d + y)) z = fderiv ℝ H (d + z) := by
  have e := h.hasFDerivAt.comp z ((hasFDerivAt_id z).const_add d)
  exact e.fderiv

/-- Metric derivative at zero shape and pure momentum. Both arguments
can carry arbitrary homogeneous and nonconstant TT components. -/
theorem Chart.metric_force (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    Tendsto (fun t : ℝ => fderiv ℝ u.H (r,0,t • p) (0,x,0) / t^2)
      (𝓝[≠] 0) (𝓝 (Real.exp r * avg (bending (field x) (dual r (field p))))) := by
  let d₀ : Input S := (r,0,0)
  let H := fun y => u.H (d₀ + y)
  let w : Input S := (0,0,p)
  let v : Input S := (0,x,0)
  have hs : ContDiffAt ℝ 3 H 0 := by
    have hu : ContDiffAt ℝ 3 u.H (d₀ + 0) := by
      rw [add_zero]
      exact (u.analytic_at h).contDiffAt
    exact hu.comp 0 (contDiffAt_const.add contDiffAt_id)
  have ev (t : ℝ) : H (t • v) = u.H (ray r x 0 t) := by
    simp [H,d₀,v,ray,Prod.smul_mk,Prod.mk_add_mk]
  have en (t : ℝ) : H (t • (-v)) = u.H (ray r (-x) 0 t) := by
    simp [H,d₀,v,ray,Prod.smul_mk,Prod.mk_add_mk]
  have ep (t : ℝ) : H (t • (w + v)) = u.H (ray r x p t) := by
    simp [H,d₀,w,v,ray,Prod.smul_mk,Prod.mk_add_mk]
  have em (t : ℝ) : H (t • (w - v)) = u.H (ray r (-x) p t) := by
    simp [H,d₀,w,v,ray,Prod.smul_mk,Prod.mk_add_mk]
  have hp := (u.kinetic_limit h x p)
  have hm := (u.kinetic_limit h (-x) p)
  simp_rw [← ep,← ev] at hp
  simp_rw [← em,← en] at hm
  have hz := u.quadratic_limit h x 0
  simp_rw [← ev] at hz
  have he := Response.mixed_from_rays hs w v hz hp hm
  rw [kinetic_opposite,kinetic_eq (k := dual r (field p)) ((field_trig p).scale _),
    show ∀ a b : ℝ, (a*b - a*(-b))/2 = a*b by intros; ring] at he
  refine he.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.ray 0 p)] with t ht
  have ee : d₀ + t • w = ray r 0 p t := by
    simp [d₀,w,ray,Prod.smul_mk,Prod.mk_add_mk]
  have hu : DifferentiableAt ℝ u.H (d₀ + t • w) := by
    rw [ee]
    exact (u.analytic_at ht).differentiableAt
  rw [show H = (fun y => u.H (d₀+y)) from rfl,base_fderiv hu,ee,ray,smul_zero]

theorem bending_scale (a k : Tensor R) (t : ℝ) :
    bending a (t • k) = t^2 • bending a k := by
  have h : act (t • k) (t • k) = t^2 • act k k := by
    funext i j
    simp only [act,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,← Finset.smul_sum,smul_smul,sq]
  rw [bending,bending,h,pair_rate,pair_rate,pair_rate,smul_sub,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,smul_smul,← sq]

theorem Chart.shear_gradient (h : Inside s u.t ((r,0,0) : Input S)) (a : Hom) (p : Coord S) :
    Tendsto (fun t : ℝ => fderiv ℝ u.H (r,0,t • p) (0,(a,0),0) / t^2)
      (𝓝[≠] 0) (𝓝 (Real.exp (-(3*r)) * avg (bending (uniform a) (field p)))) := by
  have hl := u.metric_force h (a,0) p
  rw [field_hom,dual,bending_scale,map_smul,smul_eq_mul,← mul_assoc,sq,
    ← Real.exp_add,← Real.exp_add,show r + (-(2*r) + -(2*r)) = -(3*r) by ring] at hl
  exact hl

#print axioms Chart.metric_force
#print axioms Chart.shear_gradient
end ADM.Quantum.TorusModuli
