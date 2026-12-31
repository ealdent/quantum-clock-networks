import ModularTime.AreaCenter

/-! The exact radius of an interval of feasible labels, including its
one-sided stability as an approximate budget approaches the exact budget.
The compact index K can include the two parameters and the common gain
offset. No continuity of a chosen minimizing offset is assumed. -/
noncomputable section
namespace ModularTime.Gowdy.Radius
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 700000

theorem midpoint {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |(a+b)/2-x| ≤ (b-a)/2 := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem two_points {a b x : ℝ} :
    ((b-a)/2)^2 ≤ ((x-a)^2 + (x-b)^2)/2 := by
  linarith only [sq_nonneg (x-(a+b)/2)]

variable {X : Type*} [TopologicalSpace X] {K : Set X} {gap price : X → ℝ} {E : ℝ}

theorem right_bound (hK : IsCompact K) (hp : Continuous price) (hg : Continuous gap)
    {D : ℝ} (hd : ∀ z ∈ K, price z ≤ E → gap z ≤ D)
    {b : ℝ} (hb : D < b) :
    ∃ a > E, ∀ z ∈ K, price z ≤ a → gap z < b := by
  by_cases hs : (K ∩ {z | b ≤ gap z}).Nonempty
  · obtain ⟨y,hy,hymin⟩ := (hK.inter_right (isClosed_le continuous_const hg)).exists_isMinOn
       hs hp.continuousOn
    have hle : E < price y := by
      by_contra! h
      exact hb.not_ge (hy.2.trans (hd y hy.1 h))
    refine ⟨(E+price y)/2,by linarith,fun z hz hze => ?_⟩
    by_contra! h
    have hzy : price y ≤ price z := hymin ⟨hz,h⟩
    linarith
  · refine ⟨E+1,by linarith,fun z hz _ => ?_⟩
    exact lt_of_not_ge fun hbz => hs ⟨z,hz,hbz⟩

theorem exact_limit {R : ℕ → ℝ} (hK : IsCompact K) (hp : Continuous price)
    (hg : Continuous gap) (hne : ∃ z ∈ K, price z ≤ E)
    (lower : ∀ m, ∀ z ∈ K, price z ≤ E → gap z ≤ 2*R m)
    (upper : ∀ a > E, ∀ ε > (0:ℝ), ∀ᶠ m in atTop, ∃ z ∈ K,
      price z ≤ a ∧ 2*R m ≤ gap z + ε) :
    ∃ z ∈ K, price z ≤ E ∧ (∀ y ∈ K, price y ≤ E → gap y ≤ gap z) ∧
      Tendsto R atTop (𝓝 (gap z/2)) := by
  obtain ⟨z,hz,hmax⟩ := (hK.inter_right (isClosed_le hp continuous_const)).exists_isMaxOn
    (show (K ∩ {z | price z ≤ E}).Nonempty from hne) hg.continuousOn
  have hd : ∀ y ∈ K, price y ≤ E → gap y ≤ gap z := fun y hy he => hmax ⟨hy,he⟩
  refine ⟨z,hz.1,hz.2,hd,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    exact Eventually.of_forall fun m => by linarith [lower m z hz.1 hz.2]
  · intro b hb
    obtain ⟨a,ha,hu⟩ := right_bound hK hp hg hd (by linarith : gap z < gap z/2+b)
    filter_upwards [upper a ha (b-gap z/2) (by linarith)] with m hm
    obtain ⟨y,hy,he,hr⟩ := hm
    linarith [hu y hy he]

/-- The one-parameter quantile rule produces the scalar inputs of Clip.
Here l and u are the population masses at or below and at or above T.
D is the empirical clipped mean and M its population counterpart. -/
theorem quantile {τ l u P Q D M T : ℝ}
    (hτ : 0 < τ) (ht : τ < 1) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hT : 0 ≤ T)
    (hm : 0 ≤ M) (hm' : M ≤ P) (hl : 1-τ+τ^2/2-τ^2/2 ≤ l)
    (hu : τ-τ^2/2-τ^2/2 ≤ u) (htail : u*T ≤ P) (hk : l^2 ≤ M*Q)
    (hD : |D-M| ≤ τ^2/2*T) :
    Cov.Clip τ P Q (D+τ^2/2*T) ∧ 0 < τ*(1-τ) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hD
  refine ⟨⟨hp,hq,T,M,hT,hm,?_,hm',?_,by linarith,by linarith⟩,
    mul_pos hτ (sub_pos.mpr ht)⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith : τ*(1-τ) ≤ u) hT).trans htail
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ 1-τ) (by linarith : 1-τ ≤ l) 2).trans hk

end ModularTime.Gowdy.Radius
