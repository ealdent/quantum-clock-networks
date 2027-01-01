import SplitEdgeDefectLimit

/-! # Exact cancellation and a converse on slabs of one derivative sign

The mixed bracket detects changes of the squared increment. A nonzero
constant squared increment can therefore be invisible to every lapse.
When all changes of the profile occur where the same smooth lapse has
strictly positive derivative, the upper estimate also has a converse.
-/
noncomputable section
namespace ADM.Split.EdgeDefect
open SplitLimit TorusSpace Filter Finset
open SplitADM Repeat
open KernelMove (D0)
open Transport (Stencil)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem T_zero_iff (a : Cell n → ℝ) : T n a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  funext x
  have he := congrFun h (x - rot n (arm 0 r1 n))
  simpa only [T, SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk, sub_add_cancel] using he

theorem defect_zero_iff (a : Cell n → ℝ) :
    MixTest.defect (-D0 n) a = 0 ↔ T n ((T n a - a)^2) = (T n a - a)^2 := by
  have hb (v : Cell n → ℝ) : T n (-gridEdge n 0 true v) = (mesh n)⁻¹ • (T n v - v) := by
    funext x
    have he : edgeStep n 0 true = -(arm 0 r1 n) := rfl
    simp only [T, gridEdge, he, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk, rot_neg, Pi.neg_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, add_neg_cancel_right]
    ring
  have h := T_zero_iff ((2 : ℝ) • MixTest.defect (-D0 n) a)
  rw [defect_eq, hb, smul_eq_zero, or_iff_right (inv_ne_zero (mesh_pos n).ne'), sub_eq_zero,
    ← defect_eq, smul_eq_zero, or_iff_right two_ne_zero] at h
  exact h.symm

theorem all_zero_iff (a : Cell n → ℝ) :
    (∀ f, MixTest.cost (-D0 n) a f = 0) ↔ T n ((T n a - a)^2) = (T n a - a)^2 := by
  rw [← defect_zero_iff]
  constructor
  · intro h
    exact (MixTest.self _ _).mp (h _)
  intro h f
  rw [MixTest.cost, h, mul_zero, map_zero, mul_zero]

theorem forward_uniform (f : R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, |sample n (chart.d 0 f) x - forward n (sample n f) x| < ε := by
  have he : Jets (fun n => edgeDelta n 0 false f) (chart.d 0 f) :=
    (Jets.const f).edge 0 false
  filter_upwards [Metric.tendstoUniformly_iff.mp (he.uniform []) ε hε] with n hn
  intro x
  rw [forward, ← sample_edge, ← Real.dist_eq]
  exact hn (node n x)

variable {a : (n : ℕ) → Cell n → ℝ} {m : ℝ} {f : R}

theorem eventual_lower (hm : 0 < m)
    (ha : ∀ᶠ n in atTop, ∀ x, T n (a n) x ≠ a n x → m ≤ sample n (chart.d 0 f) x) :
    ∀ᶠ n in atTop, m / 2 * increment (a n) ≤ -MixTest.cost (-D0 n) (a n) f := by
  filter_upwards [ha, forward_uniform f (half_pos hm)] with n hn he
  refine cost_lower _ fun x hx => ?_
  linarith [hn x hx, (abs_lt.mp (he x)).2]

theorem limit_iff (hm : 0 < m)
    (ha : ∀ᶠ n in atTop, ∀ x, T n (a n) x ≠ a n x → m ≤ sample n (chart.d 0 f) x) :
    Tendsto (fun n => MixTest.cost (-D0 n) (a n) f) atTop (𝓝 0) ↔
      Tendsto (fun n => increment (a n)) atTop (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => cost_limit h f⟩
  have ht : Tendsto (fun n => -MixTest.cost (-D0 n) (a n) f / (m/2)) atTop (𝓝 0) := by
    simpa using h.neg.div_const (m/2)
  refine squeeze_zero' (Eventually.of_forall fun n => increment_nonneg (a n)) ?_ ht
  filter_upwards [eventual_lower hm ha] with n hn
  rwa [le_div_iff₀ (half_pos hm), mul_comm]

/-- A single fixed positive lapse suffices on slabs where cosine is bounded away from zero. -/
theorem slab_iff (hm : 0 < m)
    (ha : ∀ᶠ n in atTop, ∀ x, T n (a n) x ≠ a n x → m ≤ Real.cos (node n x 0)) :
    Tendsto (fun n => MixTest.cost (-D0 n) (a n) (2 + sn 0)) atTop (𝓝 0) ↔
      Tendsto (fun n => increment (a n)) atTop (𝓝 0) := by
  apply limit_iff hm
  filter_upwards [ha] with n hn
  intro x hx
  have he : chart.d 0 (2 + sn 0) = cs 0 := by
    rw [map_add, show (2 : R) = 1 + 1 by ring, map_add, Derivation.map_one_eq_zero,
      d_sn, if_pos rfl, zero_add, zero_add]
  rw [he]
  exact hn x hx

#print axioms defect_zero_iff
#print axioms all_zero_iff
#print axioms forward_uniform
#print axioms eventual_lower
#print axioms limit_iff
#print axioms slab_iff

end ADM.Split.EdgeDefect
