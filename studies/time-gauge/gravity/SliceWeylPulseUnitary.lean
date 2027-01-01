import SliceWeylPulseLimit
import SliceWeylPulseMixed

/-! # Unitary exponential of the untruncated radiation field -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

private def iso (t : ℝ) : Space →ₗᵢ[ℂ] Space where
  toFun v := (converges ha h0 t v).choose
  map_add' x y := tendsto_nhds_unique (converges ha h0 t (x+y)).choose_spec
    (((converges ha h0 t x).choose_spec.add (converges ha h0 t y).choose_spec).congr'
      (Eventually.of_forall fun N => (map_add (kick t (B N a ha h0)) x y).symm))
  map_smul' c x := tendsto_nhds_unique (converges ha h0 t (c • x)).choose_spec
    ((tendsto_const_nhds.smul (converges ha h0 t x).choose_spec).congr'
      (Eventually.of_forall fun N => (map_smul (kick t (B N a ha h0)) c x).symm))
  norm_map' x := tendsto_nhds_unique (converges ha h0 t x).choose_spec.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun N => (kick_norm t (B_sa N ha h0) x).symm))

/-- The full pulse, acting on all particle numbers. -/
def U (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
    (t : ℝ) : Space →L[ℂ] Space := (iso ha h0 t).toContinuousLinearMap

theorem U_limit (t : ℝ) (x : Space) :
    Tendsto (fun N => kick t (B N a ha h0) x) atTop (𝓝 (U a ha h0 t x)) :=
  (converges ha h0 t x).choose_spec

theorem U_norm (t : ℝ) (x : Space) : ‖U a ha h0 t x‖ = ‖x‖ :=
  (iso ha h0 t).norm_map x

theorem U_dist (t : ℝ) (x y : Space) : dist (U a ha h0 t x) (U a ha h0 t y) = dist x y :=
  (iso ha h0 t).isometry.dist_eq _ _

theorem U_inner (t : ℝ) (x y : Space) :
    ⟪U a ha h0 t x,U a ha h0 t y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (iso ha h0 t).inner_map_map x y

theorem U_series_eq (t : ℝ) (x : Core) : U a ha h0 t (embed x) = series ha h0 t x := by
  obtain ⟨n,hx⟩ := has_cap x
  refine tendsto_nhds_unique (U_limit ha h0 t (embed x)) (Metric.tendsto_nhds.mpr ?_)
  intro ε he
  filter_upwards [cap_limit ha h0 n |t| ‖embed x‖ he] with N hN
  rw [dist_eq_norm]
  exact hN t le_rfl x hx le_rfl

theorem U_series (t : ℝ) (x : Core) :
    HasSum (fun k => coefficient (Complex.I * (t:ℂ)) k • embed ((radiation a ha h0 ^ k) x))
      (U a ha h0 t (embed x)) := by
  rw [U_series_eq]
  exact (entire ha h0 _ x).of_norm.hasSum

theorem U_zero : U a ha h0 0 = 1 := by
  refine ContinuousLinearMap.ext fun x => tendsto_nhds_unique (U_limit ha h0 0 x)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_))
  simp only [GroupLaw.kick_zero]

theorem U_add (s t : ℝ) : U a ha h0 (s+t) = U a ha h0 s * U a ha h0 t := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.mul_apply]
  refine tendsto_nhds_unique (U_limit ha h0 (s+t) x)
    ((U_limit ha h0 s (U a ha h0 t x)).congr_dist ?_)
  refine (tendsto_iff_dist_tendsto_zero.mp (U_limit ha h0 t x)).congr' ?_
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [GroupLaw.kick_add,ContinuousLinearMap.mul_apply,cutoff_distance,dist_comm]

theorem U_pulse (t : ℝ) : GroupLaw.Pulse (U a ha h0 t) (U a ha h0 (-t)) where
  left := by rw [← U_add,neg_add_cancel,U_zero]
  right := by rw [← U_add,add_neg_cancel,U_zero]
  inner := U_inner ha h0 t

theorem U_star (t : ℝ) : star (U a ha h0 t) = U a ha h0 (-t) := by
  have hleft : star (U a ha h0 t) * U a ha h0 t = 1 := by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,U_inner,ContinuousLinearMap.one_apply]
  exact left_inv_eq_right_inv hleft (U_pulse ha h0 t).right

theorem U_unitary (t : ℝ) : U a ha h0 t ∈ unitary (Pair.Op Space) := by
  rw [unitary.mem_iff,U_star]
  exact ⟨(U_pulse ha h0 t).left,(U_pulse ha h0 t).right⟩

#print axioms U_limit
#print axioms U_series
#print axioms U_add
#print axioms U_unitary

end ADM.Slice.Tidal.Fock.Pulse
