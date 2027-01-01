import SplitGNSTranslate

/-! # Strong continuity in the variance of the lapse difference -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- The displacement of a single copy is independent of its base lapse. -/
theorem displacement (g h f : R) (x : Space) :
    ‖T g (η f x) - T h (η f x)‖ ^ 2 =
      2 * (1 - Real.exp (-variance (g-h) / 2)) * ‖x‖ ^ 2 := by
  rw [T_η,T_η,norm_sub_rev,norm_sub_sq (𝕜:=ℂ),inner_η,add_sub_add_right_eq_sub,
    LinearIsometry.norm_map,LinearIsometry.norm_map,RCLike.re_to_complex,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←RCLike.re_to_complex,
    ←InnerProductSpace.norm_sq_eq_re_inner]
  ring

variable {ι : Type*} {l : Filter ι} {u : ι → R} {h : R}

private theorem strong_η (hu : Tendsto (fun i => variance (u i - h)) l (𝓝 0))
    (f : R) (x : Space) :
    Tendsto (fun i => T (u i) (η f x)) l (𝓝 (T h (η f x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun i => ‖T (u i) (η f x) - T h (η f x)‖ ^ 2) l (𝓝 0) := by
    simp only [displacement]
    have he := (hu.neg.div_const 2).rexp
    simpa only [neg_zero,zero_div,Real.exp_zero,sub_self,mul_zero,zero_mul] using
      (((tendsto_const_nhds (x:=(1:ℝ))).sub he).const_mul 2).mul_const (‖x‖ ^ 2)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

private theorem strong_pack (hu : Tendsto (fun i => variance (u i - h)) l (𝓝 0))
    (a : Family) : Tendsto (fun i => T (u i) (pack a)) l (𝓝 (T h (pack a))) := by
  simp only [pack_sum,map_sum]
  apply tendsto_finset_sum
  exact fun f _ => strong_η hu f _

/-- Strong convergence holds for every net with vanishing variance of the difference. -/
theorem strong_of_variance (hu : Tendsto (fun i => variance (u i - h)) l (𝓝 0)) (z : K) :
    Tendsto (fun i => T (u i) z) l (𝓝 (T h z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp pack_dense z _ he
  filter_upwards [Metric.tendsto_nhds.mp (strong_pack hu a) _ he] with i hi
  refine (dist_triangle4 _ (T (u i) (pack a)) (T h (pack a)) _).trans_lt ?_
  rw [(T (u i)).isometry.dist_eq,(T h).isometry.dist_eq,dist_comm (pack a) z]
  linarith

theorem variance_smul (t : ℝ) (f : R) : variance (t • f) = t ^ 2 * variance f := by
  rw [variance,variance,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul]
  ring

/-- Each lapse generates a strongly continuous one-parameter unitary group. -/
theorem strong (h : R) (z : K) : Continuous (fun t : ℝ => T (t • h) z) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine strong_of_variance (u:=fun t : ℝ => t • h) (h:=s • h) ?_ z
  simp only [←sub_smul,variance_smul]
  have hi : Tendsto (fun t : ℝ => t) (𝓝 s) (𝓝 s) := Filter.tendsto_id
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] using
    ((hi.sub_const s).pow 2).mul_const (variance h)

#print axioms displacement
#print axioms strong_of_variance
#print axioms variance_smul
#print axioms strong
end ADM.Split.Finite.GNS
