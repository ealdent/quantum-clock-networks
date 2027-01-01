import WeightLabels

/-! # The inverse density and the volume inequality on smooth configurations

The two atoms are separate integrals. The pointwise inverse relation of
their densities gives a lower bound for the product of the two means.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

theorem inverse_rate (z : Q) :
    region.velocity z metric.w (metricDilation.X z) = (-3/2:ℝ) • region.read z metric.w := by
  rw [velocity_w,dilation_X,project_pack ((g z).q,0) (g z).sq,unpack_pack,read_w]
  change (g z).dw (both (g z).b (g z).q) = _
  rw [Symbol.dw_eq,pair_comm,(g z).trace_dim]
  apply eval_ext
  intro x
  simp only [map_neg,map_mul,map_ofNat,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1/2 from rfl]
  ring

theorem inverse_eigen : Eigen metric.w (-3/2) := by
  unfold Eigen
  rw [scaleAt_label]
  apply Subtype.ext
  funext z
  change region.calculus.value z (metricDilation.S metric.w) =
    (-3/2:ℝ) * region.calculus.value z metric.w
  rw [metricDilation.value]
  change pairing (region.mom z metric.w) (metricDilation.X z) =
    (-3/2:ℝ) * avg (region.read z metric.w)
  rw [← region.euler,inverse_rate,map_smul,smul_eq_mul]

theorem odd_inverse : Odd metric.w := by
  refine ⟨-2,?_⟩
  convert inverse_eigen using 1
  norm_num

private theorem avg_nonnegative (s : R) (h : ∀ x, 0 ≤ eval x s) : 0 ≤ avg s := by
  by_cases hp : ∃ x, 0 < eval x s
  · obtain ⟨x,hx⟩ := hp
    exact (avg_pos_of_point _ h x hx).le
  push_neg at hp
  have e : s = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (hp x) (h x)
  rw [e,map_zero]

theorem reciprocal_quadratic (z : Q) (a : ℝ) :
    0 ≤ avg (g z).v - 2*a + a^2 * avg (g z).w := by
  have h : 0 ≤ avg ((g z).v - (2*a) • (1:R) + (a^2) • (g z).w) := by
    apply avg_nonnegative
    intro x
    have hv := g_positive z x
    have hw := congrArg (eval x) (g z).volume
    rw [map_mul,map_one] at hw
    rw [map_add,map_sub,map_smul,map_smul,map_one,smul_eq_mul,smul_eq_mul,mul_one]
    apply nonneg_of_mul_nonneg_left _ hv
    calc
      _ = (eval x (g z).v - a)^2 := by linear_combination a^2 * hw
      _ ≥ 0 := sq_nonneg _
  rwa [map_add,map_sub,map_smul,map_smul,avg_one,smul_eq_mul,smul_eq_mul,mul_one] at h

/-- The mean is normalized to have mass one. -/
theorem volume_inverse_bound (z : Q) :
    1 ≤ region.calculus.value z metric.v * region.calculus.value z metric.w := by
  change 1 ≤ avg (region.read z metric.v) * avg (region.read z metric.w)
  rw [read_v,read_w]
  apply le_of_mul_le_mul_left _ (avg_pos _ (g_positive z))
  linarith [reciprocal_quadratic z (avg (g z).v)]

#print axioms inverse_rate
#print axioms inverse_eigen
#print axioms odd_inverse
#print axioms reciprocal_quadratic
#print axioms volume_inverse_bound
end ADM.Quantum.Weight
