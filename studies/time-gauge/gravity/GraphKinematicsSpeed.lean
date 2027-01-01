import GraphKinematicsGraph

/-! # A Hellinger speed bound on each chart suffices

Only the scalar expectations are differentiated. A chart path may have
no strong derivative of its square-root densities, and the two perturbed
chart laws need not be absolutely continuous with respect to one another.
-/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- In the application the chart space is L² of a common ambient Gaussian.
Its readouts are bounded after restricting to a slightly larger chart. -/
structure Chart (D F : Type) [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  read : D →ₗ[ℂ] F →L[ℂ] F
  prod : ∀ a b v, read (a*b) v = read a (read b v)
  adj : ∀ a v w, ⟪v,read a w⟫_ℂ = ⟪read (star a) v,w⟫_ℂ
  start : F

namespace Chart
variable (c : Chart D F) (q : Tensor D)

def avg (a : D) := ⟪c.start,c.read a c.start⟫_ℂ

theorem pair (a b : D) : c.avg (star a*b) = ⟪c.read a c.start,c.read b c.start⟫_ℂ := by
  rw [avg,c.prod,c.adj,star_star]

theorem same (a : D) : ‖c.read (star a) c.start‖ = ‖c.read a c.start‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ),
    ←c.pair,←c.pair,star_star,mul_comm]

theorem difference (b : D) (y : F) :
    ‖⟪y,c.read b y⟫_ℂ-c.avg b‖ ≤
      ‖y-c.start‖ * (‖c.read b y‖ + ‖c.read b c.start‖) := by
  have h : ⟪y,c.read b y⟫_ℂ-c.avg b =
      ⟪y-c.start,c.read b y⟫_ℂ + ⟪c.read (star b) c.start,y-c.start⟫_ℂ := by
    rw [avg,inner_sub_left,inner_sub_right,←c.adj,←c.adj]
    ring
  rw [h,mul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add (norm_inner_le_norm _ _)
  rw [mul_comm,←c.same b]
  exact norm_inner_le_norm _ _

/-- A local statistical path for just one generator and one chart. -/
structure Speed (a : D) where
  path : ℝ → F
  init : path 0 = c.start
  rate : ℝ
  nonneg : 0 ≤ rate
  bound : ∀ᶠ t : ℝ in 𝓝 0, ‖path t-c.start‖ ≤ rate * |t|
  test : ∀ b, HasDerivAt (fun t => ⟪path t,c.read b (path t)⟫_ℂ)
    (c.avg (q.G a b)) 0

namespace Speed
variable {c} {q} {a : D} (p : c.Speed q a)

theorem at_start : Tendsto p.path (𝓝 0) (𝓝 c.start) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) p.bound ?_
  simpa using (tendsto_const_nhds (x:=p.rate) (f:=𝓝 (0:ℝ))).mul tendsto_id.abs

include p in
theorem score (b : D) :
    ‖c.avg (q.G a b)‖ ≤ 2*p.rate * ‖c.read b c.start‖ := by
  have h : Tendsto (fun t => ‖t⁻¹ • (⟪p.path t,c.read b (p.path t)⟫_ℂ-c.avg b)‖)
      (𝓝[≠] (0:ℝ)) (𝓝 ‖c.avg (q.G a b)‖) := by
    simpa only [zero_add,p.init,avg] using (p.test b).tendsto_slope_zero.norm
  have k : Tendsto (fun t => p.rate * (‖c.read b (p.path t)‖+‖c.read b c.start‖))
      (𝓝[≠] (0:ℝ)) (𝓝 (2*p.rate*‖c.read b c.start‖)) := by
    rw [show 2*p.rate*‖c.read b c.start‖ =
      p.rate*(‖c.read b c.start‖+‖c.read b c.start‖) by ring]
    exact (tendsto_const_nhds.mul ((((c.read b).continuous.tendsto _).comp
      p.at_start).norm.add tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto h k
  filter_upwards [p.bound.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  have hp : t ≠ 0 := hn
  rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hp),
    ←mul_assoc,mul_comm |t| p.rate]
  exact (c.difference b _).trans (mul_le_mul_of_nonneg_right ht (by positivity))

def cost (w : D) := 2*p.rate*‖c.read w‖ + ‖c.read (q.G a w) c.start‖

theorem weighted (w b : D) :
    ‖c.avg (w*q.G a b)‖ ≤ p.cost w * ‖c.read b c.start‖ := by
  have he : c.avg (w*q.G a b) =
      c.avg (q.G a (w*b)) - c.avg (q.G a w * b) := by
    rw [q.prod_right,mul_comm b,avg,avg,avg,map_add,ContinuousLinearMap.add_apply,
      inner_add_right,add_sub_cancel_right]
  rw [he,cost,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((p.score _).trans ?_) ?_)
  · rw [c.prod,mul_assoc (2*p.rate)]
    exact mul_le_mul_of_nonneg_left ((c.read w).le_opNorm _)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.nonneg)
  rw [avg,c.prod,c.adj]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [c.same])

end Speed
end Chart
#print axioms Chart.Speed.score
#print axioms Chart.Speed.weighted
end ADM.GraphKinematics
