import Beats
import Generate
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.InnerProductSpace.Dual

/- Are there states that never change? If the energy operator has states on which it is as small as one likes, there are. -/
namespace Solved
open Typical Generate Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The states on which the energy operator is defined, as states of the universe. -/
def ins (V : ℝ → J →ₗᵢ[ℂ] J) : Dom V →ₗᵢ[ℂ] J := (Dom V).subtypeₗᵢ

/-- The motion of these states. -/
noncomputable def move (V : ℝ → J →ₗᵢ[ℂ] J) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (t : ℝ) (x : Dom V) : Dom V := ⟨V t x, (gen_map Vadd t x).1⟩

/-- **This is a universe**, in each state that never changes. -/
theorem world (V0 : ∀ x, V 0 x = x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x) {ψ : Dom V →ₗ[ℂ] ℂ} (still : ∀ t x, ψ (move V Vadd t x) = ψ x) : World V (ins V) (move V Vadd) (gen V) ψ :=
  { none := V0, add := Vadd, cont := Vc, energy := hasDerivAt_gen, stays := fun _ _ => rfl, still := still }

variable [CompleteSpace J]

/-- If many linear maps are bounded on each state, they are bounded evenly. -/
theorem evenly {g : ℝ → J →L[ℂ] J} (h : ∀ x, ∃ C, ∀ T, ‖g T x‖ ≤ C) : ∃ C, 0 ≤ C ∧ ∀ T x, ‖g T x‖ ≤ C * ‖x‖ := by
  let E : ℕ → Set J := fun n => {x | ∀ T, ‖g T x‖ ≤ n}
  have cl : ∀ n, IsClosed (E n) := fun n => by
    rw [show E n = ⋂ T, {x | ‖g T x‖ ≤ n} from Set.ext fun x => by simp [E]]
    exact isClosed_iInter fun T => isClosed_le (g T).continuous.norm continuous_const
  obtain ⟨n, x₀, hx⟩ := nonempty_interior_of_iUnion_of_closed cl (Set.eq_univ_of_forall fun x => by
    obtain ⟨C, hC⟩ := h x
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact Set.mem_iUnion.mpr ⟨n, fun T => (hC T).trans hn⟩)
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx
  refine ⟨2 * n / (r / 2), by positivity, fun T x => ?_⟩
  by_cases x0 : x = 0
  · rw [x0, map_zero, norm_zero, mul_zero]
  have N0 : 0 < ‖x‖ := norm_pos_iff.mpr x0
  let c : ℂ := ((r / 2 / ‖x‖ : ℝ) : ℂ)
  have nc : ‖c‖ = r / 2 / ‖x‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have m : x₀ + c • x ∈ E n := interior_subset (hr (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, nc, div_mul_cancel₀ _ N0.ne']; linarith))
  have a : ‖g T (c • x)‖ ≤ 2 * n := by
    rw [show c • x = x₀ + c • x - x₀ by abel, map_sub]
    exact (norm_sub_le _ _).trans (by linarith [m T, (interior_subset hx : x₀ ∈ E n) T])
  rw [map_smul, norm_smul, nc, div_mul_eq_mul_div, div_le_iff₀ N0] at a
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- The sum of a state over the times from `0` to `T`. -/
noncomputable def total (V : ℝ → J →ₗᵢ[ℂ] J) (Vc : ∀ x, Continuous fun t => V t x) (T : ℝ) : J →L[ℂ] J :=
  LinearMap.mkContinuous { toFun := fun x => ∫ r in (0 : ℝ)..T, V r x
                           map_add' := fun x y => by simp only [map_add]; exact intervalIntegral.integral_add ((Vc x).intervalIntegrable _ _) ((Vc y).intervalIntegrable _ _)
                           map_smul' := fun z x => by simp only [map_smul]; exact intervalIntegral.integral_smul z _ } |T| fun x => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (f := fun r => V r x) (C := ‖x‖) fun r _ => ((V r).norm_map x).le
    rw [sub_zero, mul_comm] at this; exact this

omit [CompleteSpace J] in
theorem total_at (Vc : ∀ x, Continuous fun t => V t x) (T : ℝ) (x : J) : total V Vc T x = ∫ r in (0 : ℝ)..T, V r x := rfl

theorem moved (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x) (T s : ℝ) (x : J) : V s (total V Vc T x) = ∫ r in s..(T + s), V r x := by
  rw [total_at]
  have := (V s).toContinuousLinearMap.intervalIntegral_comp_comm ((Vc x).intervalIntegrable (μ := volume) 0 T)
  rw [show V s (∫ r in (0 : ℝ)..T, V r x) = (V s).toContinuousLinearMap (∫ r in (0 : ℝ)..T, V r x) from rfl, ← this]
  have e := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := T) (fun r => V r x) s
  rw [zero_add] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun r _ => ?_
  show V s (V r x) = V (r + s) x
  rw [← Vadd, add_comm]

/-- The sum of a state over a time is a state on which the energy operator is defined. -/
theorem smooth (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x) (T : ℝ) (x : J) : total V Vc T x ∈ Dom V := by
  have e : (fun s => V s (total V Vc T x)) = fun s => (∫ r in (0 : ℝ)..(T + s), V r x) - ∫ r in (0 : ℝ)..s, V r x := funext fun s => by
    rw [moved Vadd Vc, intervalIntegral.integral_interval_sub_left ((Vc x).intervalIntegrable _ _) ((Vc x).intervalIntegrable _ _)]
  have d : ∀ b, HasDerivAt (fun b => ∫ r in (0 : ℝ)..b, V r x) (V b x) b := fun b => intervalIntegral.integral_hasDerivAt_right ((Vc x).intervalIntegrable _ _) (Vc x).aestronglyMeasurable.stronglyMeasurableAtFilter (Vc x).continuousAt
  rw [mem_dom, e]
  have a : HasDerivAt (fun s => ∫ r in (0 : ℝ)..(T + s), V r x) (V (T + 0) x) 0 := by simpa using (d (T + 0)).comp_const_add T 0
  exact (a.sub (d 0)).differentiableAt

omit [CompleteSpace J] in
/-- If the energy operator is small on a state, this state hardly moves for a while. -/
theorem slow (V0 : ∀ x, V 0 x = x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (x : Dom V) {ε : ℝ} (h : ‖gen V x‖ ≤ ε) {t : ℝ} (t0 : 0 ≤ t) : ‖V t (x : J) - x‖ ≤ ε * t := by
  have d : ∀ s, HasDerivAt (fun t => V t (x : J)) (V s (-Complex.I • gen V x)) s := deriv_at Vadd (hasDerivAt_gen x)
  have := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := t) (fun s _ => (d s).hasDerivWithinAt) (C := ε) (fun s _ => by rw [LinearIsometry.norm_map, norm_smul, norm_neg, Complex.norm_I, one_mul]; exact h) t (Set.right_mem_Icc.mpr t0)
  rwa [V0, sub_zero] at this

omit [CompleteSpace J] in
theorem split (Vc : ∀ x, Continuous fun t => V t x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (T t : ℝ) (x : J) : total V Vc T (V t x - x) = (∫ r in T..(T + t), V r x) - ∫ r in (0 : ℝ)..t, V r x := by
  have i : ∀ a b, IntervalIntegrable (fun r => V r x) volume a b := fun a b => (Vc x).intervalIntegrable a b
  have m : total V Vc T (V t x) = ∫ r in t..(T + t), V r x := by
    have e := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := T) (fun r => V r x) t
    rw [zero_add] at e
    rw [total_at, ← e]
    exact intervalIntegral.integral_congr fun r _ => (Vadd r t x).symm
  rw [map_sub, m, total_at, ← intervalIntegral.integral_add_adjacent_intervals (i t T) (i T (T + t)), ← intervalIntegral.integral_add_adjacent_intervals (i 0 t) (i t T)]
  abel

/-- What the motion changes. -/
def changes (V : ℝ → J →ₗᵢ[ℂ] J) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) : Submodule ℂ (Dom V) := Submodule.span ℂ {z | ∃ t x, z = move V Vadd t x - x}

omit [CompleteSpace J] in
/-- The sum of a change over a long time stays bounded. -/
theorem bounded (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x) {z : Dom V} (hz : z ∈ changes V Vadd) : ∃ C, ∀ T, ‖total V Vc T (z : J)‖ ≤ C := by
  refine Submodule.span_induction (p := fun (z : Dom V) _ => ∃ C, ∀ T, ‖total V Vc T (z : J)‖ ≤ C) ?_ ⟨0, fun T => by simp⟩ ?_ ?_ hz
  · rintro _ ⟨t, x, rfl⟩
    refine ⟨‖(x : J)‖ * |t| + ‖(x : J)‖ * |t|, fun T => ?_⟩
    rw [show ((move V Vadd t x - x : Dom V) : J) = V t (x : J) - x from rfl, split Vc Vadd]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + t) (f := fun r => V r (x : J)) (C := ‖(x : J)‖) fun r _ => ((V r).norm_map _).le
      rwa [add_sub_cancel_left] at this
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (f := fun r => V r (x : J)) (C := ‖(x : J)‖) fun r _ => ((V r).norm_map _).le
      rwa [sub_zero] at this
  · rintro y z - - ⟨C, hC⟩ ⟨C', hC'⟩
    exact ⟨C + C', fun T => by rw [show ((y + z : Dom V) : J) = y + z from rfl, map_add]; exact (norm_add_le _ _).trans (add_le_add (hC T) (hC' T))⟩
  · rintro c z - ⟨C, hC⟩
    exact ⟨‖c‖ * C, fun T => by rw [show ((c • z : Dom V) : J) = c • (z : J) from rfl, map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (hC T) (norm_nonneg _)⟩

/-- A state on which the energy operator is small hardly moves, so its sum over a time grows. -/
theorem near (V0 : ∀ x, V 0 x = x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x) (x : Dom V) {ε : ℝ} (ε0 : 0 ≤ ε) (h : ‖gen V x‖ ≤ ε) {S : ℝ} (S0 : 0 ≤ S) : ‖total V Vc S (x : J) - S • (x : J)‖ ≤ ε * S * S := by
  have e : total V Vc S (x : J) - S • (x : J) = ∫ r in (0 : ℝ)..S, (V r (x : J) - x) := by
    rw [intervalIntegral.integral_sub ((Vc _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, total_at]
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := S) (f := fun r => V r (x : J) - x) (C := ε * S) fun r hr => by
    rw [Set.uIoc_of_le S0] at hr
    exact (slow V0 Vadd x h hr.1.le).trans (mul_le_mul_of_nonneg_left hr.2 ε0)
  rwa [sub_zero, abs_of_nonneg S0] at this

/-- If there are states on which the energy operator is as small as one likes, the motion does not change everything. -/
theorem few (V0 : ∀ x, V 0 x = x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x) (null : ∀ ε : ℝ, 0 < ε → ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε) : changes V Vadd ≠ ⊤ := fun all => by
  -- Otherwise sums over long times would be bounded evenly.
  obtain ⟨C, C0, hC⟩ := evenly (g := fun T : ℝ => (total V Vc T) ∘L (total V Vc 1)) fun x => bounded Vadd Vc (z := ⟨_, smooth Vadd Vc 1 x⟩) (by rw [all]; trivial)
  -- But a state that hardly moves makes them grow.
  let T := 2 * C + 2
  have T0 : 0 < T := by show 0 < 2 * C + 2; linarith
  obtain ⟨x, x1, hx⟩ := null (1 / (2 * (T + 1))) (by positivity)
  set ε := 1 / (2 * (T + 1))
  have ε0 : 0 < ε := by positivity
  have n1 : ‖(x : J)‖ = 1 := x1
  have a := near V0 Vadd Vc x ε0.le hx zero_le_one
  rw [one_smul, mul_one, mul_one] at a
  have b := near V0 Vadd Vc x ε0.le hx T0.le
  have c : ‖total V Vc T (total V Vc 1 (x : J) - x)‖ ≤ T * ε := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (f := fun r => V r (total V Vc 1 (x : J) - x)) (C := ε) fun r _ => by rw [LinearIsometry.norm_map]; exact a
    rw [sub_zero, abs_of_pos T0, mul_comm] at this; exact this
  rw [map_sub] at c
  have d : ‖total V Vc T (total V Vc 1 (x : J))‖ ≤ C := by
    have := hC T (x : J)
    rwa [n1, mul_one] at this
  have n : ‖T • (x : J)‖ = T := by rw [norm_smul, n1, mul_one, Real.norm_eq_abs, abs_of_pos T0]
  have big : T ≤ C + T * ε + ε * T * T := by
    calc T = ‖total V Vc T (total V Vc 1 (x : J)) - (total V Vc T (total V Vc 1 (x : J)) - total V Vc T (x : J)) - (total V Vc T (x : J) - T • (x : J))‖ := by
          conv_lhs => rw [← n]
          congr 1; abel
      _ ≤ C + T * ε + ε * T * T := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add d c)) b)
  have q : T * ε + ε * T * T = T / 2 := by show T * (1 / (2 * (T + 1))) + 1 / (2 * (T + 1)) * T * T = T / 2; field_simp; ring
  have : T = 2 * C + 2 := rfl
  linarith

/-- What is said with a finite length is said by a state. -/
theorem named {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ι : D →ₗᵢ[ℂ] J} (dense : DenseRange ι) {ψ : D →ₗ[ℂ] ℂ} (c : Continuous ψ) : ∃ Ψ : J, ∀ x, ⟪Ψ, ι x⟫_ℂ = ψ x := by
  let l : D →L[ℂ] ℂ := ⟨ψ, c⟩
  let φ : J →L[ℂ] ℂ := l.extend ι.toContinuousLinearMap dense ι.isometry.isUniformInducing
  refine ⟨(InnerProductSpace.toDual ℂ J).symm φ, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ContinuousLinearMap.extend_eq _ _ dense ι.isometry.isUniformInducing x

/-- A state of finite length that never changes is one on which the energy operator is defined. -/
theorem fine (V0 : ∀ x, V 0 x = x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (dense : DenseRange (ins V)) {ψ : Dom V →ₗ[ℂ] ℂ} (ψ0 : ψ ≠ 0) (still : ∀ t x, ψ (move V Vadd t x) = ψ x) : Decided.State ψ := by
  by_cases c : Continuous ψ
  · right
    obtain ⟨Ψ, h⟩ := named dense c
    have fix : ∀ t, V t Ψ = Ψ := fun t => by
      refine ext_inner_right ℂ fun y => dense.induction_on (p := fun y => ⟪V t Ψ, y⟫_ℂ = ⟪Ψ, y⟫_ℂ) y (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
      have e : ins V x = V t (ins V (move V Vadd (-t) x)) := by
        show (x : J) = V t (V (-t) x)
        rw [← Vadd, add_neg_cancel, V0]
      refine (congrArg (fun y => ⟪V t Ψ, y⟫_ℂ) e).trans ?_
      show ⟪V t Ψ, V t (ins V (move V Vadd (-t) x))⟫_ℂ = _
      rw [LinearIsometry.inner_map_map, h, h, still]
    refine ⟨⟨Ψ, (gen_fixed fix).1⟩, fun z => ψ0 (LinearMap.ext fun x => ?_), LinearMap.ext fun x => (h x).symm⟩
    have : Ψ = 0 := congrArg Subtype.val z
    rw [← h, this, inner_zero_left]; rfl
  · exact Or.inl c

/-- **States that never change exist.** Let there be states on which the energy operator is as small as one likes. Then there is a state `ψ` of the universe that is not zero and never changes. -/
theorem unchanging (V0 : ∀ x, V 0 x = x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x) (null : ∀ ε : ℝ, 0 < ε → ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε) :
    ∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V Vadd t x) = ψ x := by
  obtain ⟨ψ, ψ0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr (few V0 Vadd Vc null))
  exact ⟨ψ, ψ0, fun t x => by rw [← sub_eq_zero, ← map_sub]; exact le (Submodule.subset_span ⟨t, x, rfl⟩)⟩

#print axioms world
#print axioms evenly
#print axioms smooth
#print axioms named
#print axioms fine
#print axioms unchanging
end Solved
