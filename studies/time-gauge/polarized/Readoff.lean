import Offaxis

/- **The spacetime read off from the quantum state.** Take the state with many waves, and nothing else. For an event and a vector, each trial of `Least` has a mean value in this state. The least of these mean values over all trials is a number that belongs to the state, the event and the vector. This file proves that for large scales it goes over into the length of the vector in the curved spacetime. So the state fixes the spacetime, and the rule that finds it does not know the answer. -/
namespace Readoff
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered Weber Crossed Coherent Words Reversed Large Firm Weighed Fleet Least Pulses Offaxis
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- The mean value of the metric at the instant `t`, seen between two dampings, relative to the mean value of the damping alone. -/
noncomputable def mean {r : ℝ} (hr : 1 / 2 < r) (u : Waves) (a b : Bool) (t : ℝ) : ℂ := ⟪u, between hr t a b u⟫_ℂ / ((‖slide (ahead r (by linarith)) u‖ ^ 2 : ℝ) : ℂ)

theorem mean_sum {r : ℝ} (hr : 1 / 2 < r) (u : Waves) (a b : Bool) (t : ℝ) :
    ⟪u, between hr t a b u⟫_ℂ = ∑ d, ⟪slide (ahead r (by linarith)) (remove a d (post hr t) u), slide (ahead r (by linarith)) (remove b d (post hr t) u)⟫_ℂ := by
  have bar : (ahead r (by linarith)).bar = ahead r (by linarith) := Subtype.ext (Complex.conj_ofReal r)
  rw [between_eq, inner_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← post_bar, ← adjoint', slide_inner, bar]

/-- Two vectors that are nearly multiples of a third one. -/
theorem pair {β : Type*} {l : Filter β} {X Y s : β → Waves} {x y : ℂ} (hX : Tendsto (fun p => ‖X p - x • s p‖ / ‖s p‖) l (𝓝 0)) (hY : Tendsto (fun p => ‖Y p - y • s p‖ / ‖s p‖) l (𝓝 0)) (pos : ∀ᶠ p in l, 0 < ‖s p‖) :
    Tendsto (fun p => ⟪X p, Y p⟫_ℂ / ((‖s p‖ ^ 2 : ℝ) : ℂ)) l (𝓝 (conj x * y)) := by
  have lim : Tendsto (fun p => ‖x‖ * (‖Y p - y • s p‖ / ‖s p‖) + ‖y‖ * (‖X p - x • s p‖ / ‖s p‖) + ‖X p - x • s p‖ / ‖s p‖ * (‖Y p - y • s p‖ / ‖s p‖)) l (𝓝 0) := by
    simpa using ((hY.const_mul ‖x‖).add (hX.const_mul ‖y‖)).add (hX.mul hY)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ lim
  filter_upwards [pos] with p hp
  have hp' : ((‖s p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp 2).ne'
  have e : ⟪X p, Y p⟫_ℂ - conj x * y * ((‖s p‖ ^ 2 : ℝ) : ℂ) = conj x * ⟪s p, Y p - y • s p⟫_ℂ + y * ⟪X p - x • s p, s p⟫_ℂ + ⟪X p - x • s p, Y p - y • s p⟫_ℂ := by
    have n : ((‖s p‖ ^ 2 : ℝ) : ℂ) = ⟪s p, s p⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [n]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    ring
  have e2 : ⟪X p, Y p⟫_ℂ / ((‖s p‖ ^ 2 : ℝ) : ℂ) - conj x * y = (conj x * ⟪s p, Y p - y • s p⟫_ℂ + y * ⟪X p - x • s p, s p⟫_ℂ + ⟪X p - x • s p, Y p - y • s p⟫_ℂ) / ((‖s p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← e]
    field_simp
  rw [e2, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have k1 := norm_inner_le_norm (𝕜 := ℂ) (s p) (Y p - y • s p)
  have k2 := norm_inner_le_norm (𝕜 := ℂ) (X p - x • s p) (s p)
  have k3 := norm_inner_le_norm (𝕜 := ℂ) (X p - x • s p) (Y p - y • s p)
  calc _ ≤ ‖x‖ * (‖s p‖ * ‖Y p - y • s p‖) + ‖y‖ * (‖X p - x • s p‖ * ‖s p‖) + ‖X p - x • s p‖ * ‖Y p - y • s p‖ := by
        refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) k3)
        · rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul_of_nonneg_left k1 (norm_nonneg _)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left k2 (norm_nonneg _)
    _ = _ := by field_simp

section pulse
variable {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2)
include ξ0 hL

/-- **A single operator acts as a number, evenly for nearby instants.** -/
theorem sees_joint (a b : Bool) {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ) : (fun x : ℝ × ℝ => remove a b (post h (x.1 * x.2)) (many L x.1 0) - tones L a b τ • many L x.1 0) =o[atTop ×ˢ 𝓝 τ] fun x => size (many L) x.1 := by
  have sz : ∀ κ, (fun x : ℝ × ℝ => many L x.1 κ) =O[atTop ×ˢ 𝓝 τ] fun x => size (many L) x.1 := fun κ => (many_size ξ0 hL κ).comp_tendsto tendsto_fst
  have go : ∀ {f : ℝ × ℝ → ℂ} {v : ℂ}, Tendsto f (atTop ×ˢ 𝓝 τ) (𝓝 v) → (fun x => f x • many L x.1 0 - v • many L x.1 0) =o[atTop ×ˢ 𝓝 τ] fun x => size (many L) x.1 := fun {f v} hf => by
    have z : Tendsto (fun c => f c - v) (atTop ×ˢ 𝓝 τ) (𝓝 0) := by simpa using hf.sub_const v
    have := ((isLittleO_one_iff ℝ).mpr z).norm_norm.mul_isBigO (sz 0).norm_left
    simp only [norm_one, one_mul] at this
    refine IsLittleO.of_norm_left (this.congr_left fun c => ?_)
    rw [← sub_smul, norm_smul]
  rcases a with _ | _ <;> rcases b with _ | _
  · refine (go (fleet_gain ξ0 hL tendsto_fst tendsto_snd 0 ρ)).congr_left fun c => ?_
    rw [Fleet.many, down]
    rfl
  · refine (isLittleO_zero _ _).congr_left fun c => ?_
    rw [Fleet.many, side]
    simp [tones]
  · have o : (fun x : ℝ × ℝ => remove true false (post h (x.1 * x.2)) (many L x.1 0)) =o[atTop ×ˢ 𝓝 τ] fun x => size (many L) x.1 := by
      refine IsLittleO.trans_isBigO (isLittleO_iff.mpr fun η η0 => ?_) (sz (0 - 1))
      filter_upwards [tendsto_fst.eventually (cross_even ξ0 hL 0 h η0)] with x hx using hx _
    refine o.congr_left fun c => ?_
    simp [tones]
  · refine (go (fleet_loss ξ0 hL tendsto_fst tendsto_snd 0 ρ)).congr_left fun c => ?_
    rw [Fleet.many, last]
    rfl

/-- **The mean value of the metric goes over into the classical metric, evenly for nearby instants.** -/
theorem mean_joint {r : ℝ} (hr : 1 / 2 < r) (a b : Bool) (τ : ℝ) : Tendsto (fun x : ℝ × ℝ => mean hr (many L x.1 0) a b (x.1 * x.2)) (atTop ×ˢ 𝓝 τ) (𝓝 (shaped (tones L) a b τ)) := by
  have r0 : 0 ≤ r := by linarith
  let s : ℝ × ℝ → Waves := fun x => slide (ahead r r0) (many L x.1 0)
  have pos : ∀ᶠ x in atTop ×ˢ 𝓝 τ, 0 < ‖s x‖ := by
    filter_upwards [tendsto_fst.eventually (many_slid ξ0 hL 0 r0)] with x hx
    show 0 < ‖slide (ahead r r0) (many L x.1 0)‖
    rw [hx]
    exact crest_ne _
  have big : (fun x : ℝ × ℝ => size (many L) x.1) =O[atTop ×ˢ 𝓝 τ] s := by
    have := ((many_solid ξ0 hL).lasts (0 + r)).comp_tendsto (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 τ) atTop)
    refine this.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [tendsto_fst.eventually (many_slid ξ0 hL 0 r0)] with x hx using hx.symm
  have one : ∀ a d, Tendsto (fun x : ℝ × ℝ => ‖slide (ahead r r0) (remove a d (post hr (x.1 * x.2)) (many L x.1 0)) - tones L a d τ • s x‖ / ‖s x‖) (atTop ×ˢ 𝓝 τ) (𝓝 0) := fun a d => by
    have o := (sees_joint ξ0 hL a d hr τ).trans_isBigO big
    have o' : (fun x : ℝ × ℝ => slide (ahead r r0) (remove a d (post hr (x.1 * x.2)) (many L x.1 0)) - tones L a d τ • s x) =o[atTop ×ˢ 𝓝 τ] s := by
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)) o
      show ‖_ - tones L a d τ • slide (ahead r r0) (many L x.1 0)‖ ≤ _
      rw [← map_smul, ← map_sub, one_mul]
      exact Cluster.slide_short _ _
    exact o'.norm_norm.tendsto_div_nhds_zero
  have lim := (pair (one a true) (one b true) pos).add (pair (one a false) (one b false) pos)
  rw [shaped, Fintype.sum_bool]
  refine lim.congr fun x => ?_
  rw [mean, mean_sum, Fintype.sum_bool, add_div]

omit ξ0 hL in
/-- If something goes to zero evenly for nearby instants, it does so evenly on every bounded stretch of time. -/
theorem evenly {F : ℝ × ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K) (h : ∀ τ ∈ K, Tendsto F (atTop ×ˢ 𝓝 τ) (𝓝 0)) {η : ℝ} (η0 : 0 < η) : ∀ᶠ c in atTop, ∀ τ ∈ K, ‖F (c, τ)‖ < η := by
  have near : ∀ τ ∈ K, {x | ‖F x‖ < η} ∈ (atTop : Filter ℝ) ×ˢ 𝓝 τ := fun τ hτ => by
    have n := (h τ hτ).norm
    rw [norm_zero] at n
    exact n.eventually_lt_const η0
  obtain ⟨U, hU, V, hV, sub⟩ := Filter.mem_prod_iff.mp (hK.mem_prod_nhdsSet_of_forall near)
  filter_upwards [hU] with c hc τ hτ
  exact sub (Set.mk_mem_prod hc (subset_of_mem_nhdsSet hV hτ))

/-- The same for all instants of a bounded stretch of time at once. -/
theorem mean_even {r : ℝ} (hr : 1 / 2 < r) {K : Set ℝ} (hK : IsCompact K) {η : ℝ} (η0 : 0 < η) : ∀ᶠ c in atTop, ∀ a b, ∀ τ ∈ K, ‖mean hr (many L c 0) a b (c * τ) - shaped (tones L) a b τ‖ < η := by
  have s : ∀ a b, Continuous (shaped (tones L) a b) := fun a b => continuous_finset_sum _ fun d _ => (Complex.continuous_conj.comp (tones_continuous ξ0 hL a d)).mul (tones_continuous ξ0 hL b d)
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  refine evenly (F := fun x => mean hr (many L x.1 0) a b (x.1 * x.2) - shaped (tones L) a b x.2) hK (fun τ _ => ?_) η0
  have t := (mean_joint ξ0 hL hr a b τ).sub (((s a b).tendsto τ).comp (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 τ) (𝓝 τ)))
  rw [sub_self] at t
  exact t
end pulse

/-- The metric at the instant `t`, as a function of `t`, is continuous between two dampings. -/
theorem mean_continuous {r : ℝ} (hr : 1 / 2 < r) (u : Waves) (a b : Bool) (c : ℝ) : Continuous fun τ => mean hr u a b (c * τ) := by
  have e := entries_continuous hr [0] (fun _ : Fin 1 => (a, b)) c u
  have d : Continuous fun τ : ℝ => fun _ : Fin 1 => τ := continuous_pi fun _ => continuous_id
  have i := (continuous_const (y := into u)).inner (𝕜 := ℂ) (e.comp d)
  refine (i.div_const ((‖slide (ahead r (by linarith)) u‖ ^ 2 : ℝ) : ℂ)).congr fun τ => ?_
  rw [mean]
  refine congrArg (· / _) ?_
  exact into.inner_map_map _ _

/-- Both squares of a vector together. -/
theorem form_near {g g' : Bool → Bool → ℂ} {η : ℝ} (h : ∀ a b, ‖g a b - g' a b‖ ≤ η) (u : Bool → ℂ) : ‖form g u - form g' u‖ ≤ 2 * η * (‖u false‖ ^ 2 + ‖u true‖ ^ 2) := by
  have η0 : 0 ≤ η := (norm_nonneg _).trans (h true true)
  have one : ∀ a b, ‖conj (u a) * g a b * u b - conj (u a) * g' a b * u b‖ ≤ η * (‖u a‖ * ‖u b‖) := fun a b => by
    rw [show conj (u a) * g a b * u b - conj (u a) * g' a b * u b = conj (u a) * (g a b - g' a b) * u b by ring, norm_mul, norm_mul, RCLike.norm_conj]
    calc _ = ‖g a b - g' a b‖ * (‖u a‖ * ‖u b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h a b) (by positivity)
  simp only [form, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => one a b)).trans ?_)
  simp only [Fintype.sum_bool]
  nlinarith [mul_nonneg η0 (sq_nonneg (‖u false‖ - ‖u true‖))]

theorem trial_even {m : Bool → Bool → ℝ → ℂ} (cm : ∀ a b, Continuous (m a b)) {q : ℂ → Bool → ℂ} (hq : ∀ a, Good fun z => q z a) (ρ τ : ℝ) : Continuous fun θ => form (fun a b => m a b (τ + ρ * Real.cos θ)) (q (rim θ)) := by
  unfold form
  exact continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ((Complex.continuous_conj.comp (hq a).continuous).mul ((cm a b).comp (continuous_const.add (continuous_const.mul Real.continuous_cos)))).mul (hq b).continuous

section pulse
variable {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2)
include ξ0 hL

/-- No length on the axis gets very small. -/
theorem axis_large (t : ℝ) (u : Bool → ℂ) : ‖u false‖ ^ 2 + ‖u true‖ ^ 2 ≤ Real.exp ((L.map Prod.snd).sum / ξ) ^ 2 * (form (fun a b => shaped (tones L) a b t) u).re := by
  have pos : ∀ p ∈ L, 0 < p.1.re := fun p hp => ξ0.trans_le (hL p hp).1
  have e : (fun a b => shaped (tones L) a b t) = Pulses.place L 0 t := by
    funext a b
    rw [shaped_tones, Pulses.place, height_axis t pos]
  rw [e, form_place, Complex.ofReal_re, height_axis t pos]
  have up := tones_bounded ξ0 hL
  have sq : ∀ a, (shaped (tones L) a a t).re ≤ Real.exp ((L.map Prod.snd).sum / ξ) ^ 2 := fun a => by
    have s : (shaped (tones L) a a t) = ((‖tones L a a t‖ ^ 2 : ℝ) : ℂ) := by
      rw [shaped, Fintype.sum_bool]
      cases a <;> simp only [tones, if_true, if_false, Bool.true_eq_false, Bool.false_eq_true, map_zero, zero_mul, add_zero, zero_add] <;> rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [s, Complex.ofReal_re]
    exact pow_le_pow_left₀ (norm_nonneg _) (up a a t) 2
  have k1 := sq false
  have k2 := sq true
  rw [shaped_tones, if_pos rfl, Complex.ofReal_re] at k1 k2
  simp only [if_true, Bool.false_eq_true, if_false] at k1 k2
  have one : Real.exp (rise L t) * Real.exp (-rise L t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have p1 := Real.exp_pos (rise L t)
  have p2 := Real.exp_pos (-rise L t)
  have a1 : 1 ≤ Real.exp ((L.map Prod.snd).sum / ξ) ^ 2 * Real.exp (rise L t) := by rw [← one, mul_comm]; exact mul_le_mul_of_nonneg_right k2 p1.le
  have a2 : 1 ≤ Real.exp ((L.map Prod.snd).sum / ξ) ^ 2 * Real.exp (-rise L t) := by rw [← one]; exact mul_le_mul_of_nonneg_right k1 p2.le
  nlinarith [mul_le_mul_of_nonneg_left a1 (sq_nonneg ‖u false‖), mul_le_mul_of_nonneg_left a2 (sq_nonneg ‖u true‖)]

/-- If a metric on the axis is near to the classical one, then every trial has nearly the same average, relative to the size of the average. -/
theorem average_near {m : Bool → Bool → ℝ → ℂ} (cm : ∀ a b, Continuous (m a b)) {η ρ τ : ℝ} (h : ∀ a b, ∀ t ∈ Set.Icc (τ - |ρ|) (τ + |ρ|), ‖m a b t - shaped (tones L) a b t‖ ≤ η) {q : ℂ → Bool → ℂ} (hq : ∀ a, Good fun z => q z a) :
    ‖average m q ρ τ - average (shaped (tones L)) q ρ τ‖ ≤ 2 * η * Real.exp ((L.map Prod.snd).sum / ξ) ^ 2 * (average (shaped (tones L)) q ρ τ).re := by
  have cs : ∀ a b, Continuous (shaped (tones L) a b) := fun a b => continuous_finset_sum _ fun d _ => (Complex.continuous_conj.comp (tones_continuous ξ0 hL a d)).mul (tones_continuous ξ0 hL b d)
  have i1 := averaged (trial_even cm hq ρ τ)
  have i2 := averaged (trial_even cs hq ρ τ)
  have re := integral_re i2
  simp only [RCLike.re_to_complex] at re
  have inside : ∀ θ, τ + ρ * Real.cos θ ∈ Set.Icc (τ - |ρ|) (τ + |ρ|) := fun θ => by
    have k : |ρ * Real.cos θ| ≤ |ρ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have := abs_le.mp k
    constructor <;> linarith
  have η0 : 0 ≤ η := (norm_nonneg _).trans (h true true _ (inside 0))
  rw [average, average, ← integral_sub i1 i2, ← re, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((i2.re).const_mul _) (Eventually.of_forall fun θ => ?_)
  refine (form_near (fun a b => h a b _ (inside θ)) _).trans ?_
  have := mul_le_mul_of_nonneg_left (axis_large ξ0 hL (τ + ρ * Real.cos θ) (q (rim θ))) (by positivity : 0 ≤ 2 * η)
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **The state fixes the spacetime.** For the state with many waves take the least mean value of the length of the vector `v` at the event `c x` over all trials. For large `c` it goes over into the length in the curved spacetime at the event `x`. -/
theorem least_mean {r : ℝ} (hr : 1 / 2 < r) (x : ℝ × ℝ) (v : Bool → ℂ) :
    Tendsto (fun c => sInf {s : ℝ | ∃ q, Trial q v ∧ s = (average (fun a b τ => mean hr (many L c 0) a b (c * τ)) q x.1 x.2).re}) atTop (𝓝 (span L x v)) := by
  have pos : ∀ p ∈ L, 0 < p.1.re := fun p hp => ξ0.trans_le (hL p hp).1
  have G0 : 0 ≤ span L x v := by unfold span; positivity
  let K := Real.exp ((L.map Prod.snd).sum / ξ) ^ 2
  have K0 : 0 < K := by positivity
  rw [Metric.tendsto_nhds]
  intro ε ε0
  let δ := min 1 (ε / (span L x v + 1))
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  have δε : δ * span L x v < ε := by
    calc δ * span L x v ≤ ε / (span L x v + 1) * span L x v := mul_le_mul_of_nonneg_right (min_le_right _ _) G0
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have ev := mean_even ξ0 hL hr (isCompact_Icc (a := x.2 - |x.1|) (b := x.2 + |x.1|)) (η := δ / (2 * K)) (by positivity)
  filter_upwards [ev] with c hc
  have near : ∀ q, Trial q v → |(average (fun a b τ => mean hr (many L c 0) a b (c * τ)) q x.1 x.2).re - (average (shaped (tones L)) q x.1 x.2).re| ≤ δ * (average (shaped (tones L)) q x.1 x.2).re := fun q hq => by
    have n := average_near ξ0 hL (fun a b => mean_continuous hr (many L c 0) a b c) (fun a b t ht => (hc a b t ht).le) hq.good (ρ := x.1) (τ := x.2)
    rw [show 2 * (δ / (2 * K)) * Real.exp ((L.map Prod.snd).sum / ξ) ^ 2 = δ by show 2 * (δ / (2 * K)) * K = δ; field_simp] at n
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans n
  have low : ∀ s ∈ {s : ℝ | ∃ q, Trial q v ∧ s = (average (fun a b τ => mean hr (many L c 0) a b (c * τ)) q x.1 x.2).re}, (1 - δ) * span L x v ≤ s := by
    rintro s ⟨q, hq, rfl⟩
    have a := (abs_le.mp (near q hq)).1
    have b := mul_le_mul_of_nonneg_left (span_least pos x v hq) (sub_nonneg.mpr (min_le_left 1 (ε / (span L x v + 1))))
    change (1 - δ) * _ ≤ (1 - δ) * _ at b
    linarith
  have bt := best_good pos x v
  have up : sInf {s : ℝ | ∃ q, Trial q v ∧ s = (average (fun a b τ => mean hr (many L c 0) a b (c * τ)) q x.1 x.2).re} ≤ (1 + δ) * span L x v := by
    refine (csInf_le ⟨_, low⟩ ⟨_, bt, rfl⟩).trans ?_
    have a := (abs_le.mp (near _ bt)).2
    rw [best_value pos, Complex.ofReal_re] at a
    linarith
  have dn := le_csInf (Set.nonempty_of_mem (show _ ∈ {s : ℝ | ∃ q, Trial q v ∧ s = (average (fun a b τ => mean hr (many L c 0) a b (c * τ)) q x.1 x.2).re} from ⟨_, bt, rfl⟩)) low
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end pulse

/-- **The mean value of the observable of one length** is the average of the mean values of the metric on the axis. -/
theorem lengths_mean {r : ℝ} (hr : 1 / 2 < r) (c : ℝ) (u : Waves) {q : ℂ → Bool → ℂ} (hq : ∀ a, Good fun z => q z a) (x : ℝ × ℝ) :
    ⟪into u, lengths hr c (fun _ : Fin 1 => q) (fun _ => x) [0] u⟫_ℂ / ((‖slide (ahead r (by linarith)) u‖ ^ 2 : ℝ) : ℂ) = average (fun a b τ => mean hr u a b (c * τ)) q x.1 x.2 := by
  have cw := weight_continuous (fun (_ : Fin 1) b => trial_continuous hq b)
  have cF : Continuous fun θ => ∑ B, weight (fun _ : Fin 1 => trial q) θ B • into (meters hr c (entries [0] B (instants (fun _ => x) θ)) u) := continuous_finset_sum _ fun B _ => (cw B).smul ((entries_continuous hr [0] B c u).comp (instants_continuous _))
  have e : ∀ θ : Fin 1 → ℝ, ⟪into u, ∑ B, weight (fun _ : Fin 1 => trial q) θ B • into (meters hr c (entries [0] B (instants (fun _ => x) θ)) u)⟫_ℂ = ∏ i : Fin 1, form (fun a b => ⟪u, between hr (c * (x.2 + x.1 * Real.cos (θ i))) a b u⟫_ℂ) (q (rim (θ i))) := fun θ => by
    rw [Fin.prod_univ_one, form, inner_sum, ← (Equiv.funUnique (Fin 1) (Bool × Bool)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_right, into.inner_map_map, weight, Fin.prod_univ_one]
    show conj (q (rim (θ 0)) a) * q (rim (θ 0)) b * ⟪u, between hr (c * (x.2 + x.1 * Real.cos (θ 0))) a b u⟫_ℂ = _
    ring
  rw [lengths, products, ← integral_inner (turns_averaged cF)]
  simp only [e]
  rw [turns_prod fun _ φ => form (fun a b => ⟪u, between hr (c * (x.2 + x.1 * Real.cos φ)) a b u⟫_ℂ) (q (rim φ)), Fin.prod_univ_one, average, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only [form, mean, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The spacetime read off from the quantum state.** There are many waves, about `ν c` at the point `c ζ` for each pair `(ζ, ν)` in the list `L`. For an event at the distance `c ρ` and the time `c τ` and for a vector `v`, take the mean value of the length with each trial, relative to the mean value of the dampings alone. For large `c` the least of these numbers over all trials goes over into the length of `v` at the event in the curved spacetime. Nothing in this rule depends on the spacetime that comes out. -/
theorem read_off {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {r : ℝ} (hr : 1 / 2 < r) (x : ℝ × ℝ) (v : Bool → ℂ) :
    Tendsto (fun c => sInf {s : ℝ | ∃ q, Trial q v ∧ s = (⟪into (crest (waves c L)), lengths hr c (fun _ : Fin 1 => q) (fun _ => x) [0] (crest (waves c L))⟫_ℂ / ((‖slide (ahead r (by linarith)) (crest (waves c L))‖ ^ 2 : ℝ) : ℂ)).re}) atTop (𝓝 (span L x v)) := by
  refine (least_mean ξ0 hL hr x v).congr fun c => ?_
  have z : Fleet.many L c 0 = crest (waves c L) := by rw [Fleet.many, fleet_zero]
  rw [z]
  congr 1
  ext s
  refine exists_congr fun q => and_congr_right fun hq => ?_
  rw [lengths_mean hr c _ hq.good x]

#print axioms mean_sum
#print axioms pair
#print axioms sees_joint
#print axioms mean_joint
#print axioms evenly
#print axioms mean_even
#print axioms mean_continuous
#print axioms form_near
#print axioms trial_even
#print axioms axis_large
#print axioms average_near
#print axioms least_mean
#print axioms lengths_mean
#print axioms read_off
end Readoff
