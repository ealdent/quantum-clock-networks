import GowdyBinaryDecision

/-! # One finite binary decision in each experiment

One threshold and one common phase apply to the two candidate dynamics.
The theorem for varying input vectors uses only convergence of the two
average residuals. For fixed inputs it suffices to know the two strong
limits. -/

noncomputable section
namespace ADM.Gowdy.Binary
open Filter
open scoped Topology
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : ℕ → H ≃ₗᵢ[ℂ] H} {V : ℕ → K ≃ₗᵢ[ℂ] K} {c d : ℂ}

/-- Coordinate changes which match the individual observables also match
each output amplitude. This needs no commutation hypothesis. -/
theorem branch_intertwine (J : H →ₗᵢ[ℂ] K) (hj : ∀ i x, J (U i x) = V i (J x))
    (N : ℕ) (e : Fin N → Bool) (x : H) :
    J (branch U N e x) = branch V N e (J x) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    have hp (b : Bool) : J (port (U N) b x) = port (V N) b (J x) := by
      simp only [port_apply, ← Complex.coe_smul, map_smul, map_add, hj]
    rw [branch, branch, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih, hp]

theorem chance_intertwine (hcd : c ≠ d) (J : H →ₗᵢ[ℂ] K)
    (hj : ∀ i x, J (U i x) = V i (J x)) (N : ℕ) (x : H) :
    chance hcd V N (J x) = chance hcd U N x := by
  have ha : ∀ i y, J (aligned hcd U i y) = aligned hcd V i (J y) := by
    intro i y
    rw [aligned_apply, aligned_apply, map_smul, hj]
  refine Finset.sum_congr rfl ?_
  intro e _
  change ‖branch (aligned hcd V) N e (J x)‖^2 =
    ‖branch (aligned hcd U) N e x‖^2
  rw [← branch_intertwine J ha, J.norm_map]

private theorem upper_zero {x : ℕ → H} {z : ℂ}
    (hx : ∀ N, ‖x N‖ = 1)
    (ha : Tendsto (fun N => ‖average U N (x N) - z • x N‖) atTop (𝓝 0))
    (r : ℝ) :
    Tendsto (fun N => (‖average U N (x N) - z • x N‖^2 + ‖x N‖^2 / (N:ℝ)) / r^2)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => 1 / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [hx, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_div] using
    ((ha.pow 2).add hn).div_const (r^2)

/-- This includes a single fixed family of readouts by taking V equal to U.
Both the inputs and the input spaces can otherwise be unrelated. -/
theorem separate_varying (hcd : c ≠ d)
    (hU : ∀ i j x, U i (U j x) = U j (U i x))
    (hV : ∀ i j y, V i (V j y) = V j (V i y))
    {x : ℕ → H} {y : ℕ → K} (hx : ∀ N, ‖x N‖ = 1) (hy : ∀ N, ‖y N‖ = 1)
    (ha : Tendsto (fun N => ‖average U N (x N) - c • x N‖) atTop (𝓝 0))
    (hb : Tendsto (fun N => ‖average V N (y N) - d • y N‖) atTop (𝓝 0)) :
    Tendsto (fun N => chance hcd U N (x N)) atTop (𝓝 1) ∧
    Tendsto (fun N => chance hcd V N (y N)) atTop (𝓝 0) := by
  constructor
  · have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub (upper_zero hx ha (‖c-d‖/2))
    rw [sub_zero] at h₁
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have h := sub_le_comm.mp (first_error hcd hU hN (x N))
      simpa only [hx, one_pow] using h
    · exact Eventually.of_forall fun N => by
        simpa only [hx, one_pow] using (chance_bounds hcd U N (x N)).2
  · refine squeeze_zero' (Eventually.of_forall fun N => (chance_bounds hcd V N (y N)).1)
      ?_ (upper_zero hy hb (‖c-d‖/2))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact second_error hcd hV hN (y N)

/-- For each pair of fixed unit inputs, the same output test distinguishes
the two limits with vanishing error. -/
theorem separate (hcd : c ≠ d)
    (hU : ∀ i j x, U i (U j x) = U j (U i x))
    (hV : ∀ i j y, V i (V j y) = V j (V i y))
    {x : H} {y : K} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : Tendsto (fun N : ℕ => (N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, U i x) atTop (𝓝 (c • x)))
    (hb : Tendsto (fun N : ℕ => (N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, V i y) atTop (𝓝 (d • y))) :
    Tendsto (fun N => chance hcd U N x) atTop (𝓝 1) ∧
    Tendsto (fun N => chance hcd V N y) atTop (𝓝 0) :=
  separate_varying hcd hU hV (x := fun _ => x) (y := fun _ => y)
    (fun _ => hx) (fun _ => hy) (tendsto_iff_norm_sub_tendsto_zero.mp ha)
    (tendsto_iff_norm_sub_tendsto_zero.mp hb)

#print axioms branch_intertwine
#print axioms chance_intertwine
#print axioms separate_varying
#print axioms separate

end ADM.Gowdy.Binary
