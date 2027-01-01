import Weighed

/- **The curved spacetime, for every observable.** The waves of `Weber`, whose number grows with the scale, are states with a definite geometry in the sense of `Firm`. So every product of the metric on the axis, at any number of instants and with any weights, is sharp at large scales, with the value of the classical curved spacetime. The energy is sharp as well. -/
namespace Fleet
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered Weber Crossed Coherent Words Reversed Large Firm Weighed
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- **Many small steps give an exponential.** -/
theorem compound {α : Type*} {l : Filter α} {g : α → ℂ} {n : α → ℕ} {v : ℂ} (g0 : Tendsto g l (𝓝 0)) (h : Tendsto (fun c => (n c : ℂ) * g c) l (𝓝 v)) : Tendsto (fun c => (1 + g c) ^ n c) l (𝓝 (Complex.exp v)) := by
  have small : Tendsto (fun c => (n c : ℝ) * ‖g c‖ ^ 2 * Real.exp ((n c : ℝ) * ‖g c‖)) l (𝓝 0) := by
    have m := g0.norm
    rw [norm_zero] at m
    have t := (h.norm.mul m).mul ((Real.continuous_exp.tendsto _).comp h.norm)
    rw [mul_zero, zero_mul] at t
    refine t.congr fun c => ?_
    have : ‖(n c : ℂ) * g c‖ = (n c : ℝ) * ‖g c‖ := by rw [norm_mul, Complex.norm_natCast]
    simp only [Function.comp_def, this]
    ring
  have diff : Tendsto (fun c => (1 + g c) ^ n c - Complex.exp ((n c : ℂ) * g c)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ small
    have ev : ∀ᶠ c in l, ‖g c‖ < 1 := by
      have := g0.norm
      rw [norm_zero] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [ev] with c hc
    exact pow_close hc.le (n c)
  have total := diff.add ((Complex.continuous_exp.tendsto _).comp h)
  rw [zero_add] at total
  exact total.congr fun c => by simp

section scales
variable {α : Type*} {l : Filter α} {C : α → ℝ} (hC : Tendsto C l atTop) {W : α → ℂ} {w : ℂ} (hW : Tendsto W l (𝓝 w)) (w0 : w ≠ 0)
include hC

theorem inv_scale : Tendsto (fun c => ((C c : ℂ))⁻¹) l (𝓝 0) := by
  have := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero).comp hC
  simpa [Function.comp_def] using this

include hW w0 in
theorem scale_inv (a : ℂ) : Tendsto (fun c => (C c : ℂ) * (C c * W c + a)⁻¹) l (𝓝 w⁻¹) := by
  have t : Tendsto (fun c => (W c + a * ((C c : ℂ))⁻¹)⁻¹) l (𝓝 w⁻¹) := by simpa using (hW.add ((inv_scale hC).const_mul a)).inv₀ (by rw [mul_zero, add_zero]; exact w0)
  refine t.congr' ?_
  filter_upwards [hC.eventually (eventually_gt_atTop 0)] with c hc
  have : (C c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [show W c + a * ((C c : ℂ))⁻¹ = (C c : ℂ)⁻¹ * (C c * W c + a) by field_simp, mul_inv, inv_inv]

include hW w0 in
theorem inv_far (a : ℂ) : Tendsto (fun c => (C c * W c + a)⁻¹) l (𝓝 0) := by
  have := (inv_scale hC).mul (scale_inv hC hW w0 a)
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [hC.eventually (eventually_gt_atTop 0)] with c hc
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]

theorem count {ν : ℝ} (ν0 : 0 ≤ ν) : Tendsto (fun c => (⌊ν * C c⌋₊ : ℂ) * ((C c : ℂ))⁻¹) l (𝓝 ν) := by
  have := ((Complex.continuous_ofReal.tendsto ν).comp (tendsto_nat_floor_mul_div_atTop ν0)).comp hC
  refine this.congr fun c => ?_
  simp [div_eq_mul_inv]

include hW w0 in
theorem count_scale {ν : ℝ} (ν0 : 0 ≤ ν) (a : ℂ) : Tendsto (fun c => (⌊ν * C c⌋₊ : ℂ) * (C c * W c + a)⁻¹) l (𝓝 (ν * w⁻¹)) := by
  refine ((count hC ν0).mul (scale_inv hC hW w0 a)).congr' ?_
  filter_upwards [hC.eventually (eventually_gt_atTop 0)] with c hc
  have : (C c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  field_simp
end scales

/-- One cluster of waves, at the damping `κ`. -/
noncomputable def knot (c κ : ℝ) (p : ℂ × ℝ) : List Right := if h : 1 / 2 < (c * p.1 + κ : ℂ).re then List.replicate ⌊p.2 * c⌋₊ ⟨c * p.1 + κ, h⟩ else []

/-- All waves, at the damping `κ`. -/
noncomputable def fleet (c κ : ℝ) (L : List (ℂ × ℝ)) : List Right := L.flatMap (knot c κ)

/-- Without damping these are the waves of `Weber`. -/
theorem fleet_zero (c : ℝ) (L : List (ℂ × ℝ)) : fleet c 0 L = waves c L := by
  refine congrArg (fun f => L.flatMap f) (funext fun p => ?_)
  simp only [knot, clump, Complex.ofReal_zero, add_zero]

/-- The states. -/
noncomputable def many (L : List (ℂ × ℝ)) (c κ : ℝ) : Waves := crest (fleet c κ L)

section solid
variable {L : List (ℂ × ℝ)} {ξ : ℝ}

theorem deep (ξ0 : 0 < ξ) (κ B : ℝ) : ∀ᶠ c : ℝ in atTop, ∀ z : ℂ, ξ ≤ z.re → B ≤ (c * z + κ : ℂ).re := by
  filter_upwards [eventually_ge_atTop ((B - κ) / ξ), eventually_ge_atTop 0] with c hc c0 z hz
  rw [div_le_iff₀ ξ0] at hc
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  linarith [mul_le_mul_of_nonneg_left hz c0]

theorem fleet_far {c κ B : ℝ} (hL : ∀ p ∈ L, B ≤ (c * p.1 + κ : ℂ).re) : ∀ z ∈ fleet c κ L, B ≤ z.1.re := fun z hz => by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hz
  rw [knot] at h
  split_ifs at h with w
  · rw [List.eq_of_mem_replicate h]
    exact hL p hp
  · exact absurd h List.not_mem_nil

theorem fleet_length {c : ℝ} (κ : ℝ) (c0 : 0 ≤ c) (hL : ∀ p ∈ L, 0 ≤ p.2) : ((fleet c κ L).length : ℝ) ≤ (L.map Prod.snd).sum * c := by
  induction L with
  | nil => simp [fleet]
  | cons p L ih =>
    have i := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have p0 := hL p List.mem_cons_self
    have one : ((knot c κ p).length : ℝ) ≤ p.2 * c := by
      rw [knot]
      split_ifs
      · rw [List.length_replicate]
        exact Nat.floor_le (by positivity)
      · rw [List.length_nil, Nat.cast_zero]
        positivity
    rw [fleet, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact add_le_add one i

theorem fleet_damped {c κ k : ℝ} (hk : 0 ≤ k) (hL : ∀ p ∈ L, 1 / 2 < (c * p.1 + κ : ℂ).re) : (fleet c κ L).map (shifted (ahead k hk)) = fleet c (κ + k) L := by
  rw [fleet, List.map_flatMap, fleet]
  refine List.flatMap_congr fun p hp => ?_
  have h1 := hL p hp
  have h2 : 1 / 2 < (c * p.1 + (κ + k : ℝ) : ℂ).re := by
    rw [Complex.add_re, Complex.ofReal_re] at h1 ⊢
    linarith
  rw [knot, knot, dif_pos h1, dif_pos h2, List.map_replicate]
  refine congrArg _ (Subtype.ext ?_)
  show (c * p.1 + κ : ℂ) + k = c * p.1 + (κ + k : ℝ)
  push_cast
  ring

variable (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2)
include ξ0 hL

theorem many_slid (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) : ∀ᶠ c in atTop, slide (ahead k hk) (many L c κ) = many L c (κ + k) := by
  filter_upwards [deep ξ0 κ 1] with c hc
  rw [many, crest_slide, fleet_damped hk fun p hp => by linarith [hc p.1 (hL p hp).1]]
  rfl

/-- How many waves there are for each unit of distance. -/
noncomputable def density (L : List (ℂ × ℝ)) (ξ : ℝ) : ℝ := 2 * (L.map Prod.snd).sum / ξ

theorem density_nonneg : 0 ≤ density L ξ := by
  have := count_nonneg L fun p hp => (hL p hp).2
  rw [density]
  positivity

/-- The waves are many and far away, in the sense that the estimates need. -/
theorem fleet_fits (κ B G : ℝ) : ∀ᶠ c in atTop, ∃ g : ℝ, G ≤ g ∧ 1 ≤ g ∧ ((fleet c κ L).length : ℝ) ≤ density L ξ * g ∧ ∀ z ∈ fleet c κ L, B + g ≤ z.1.re := by
  filter_upwards [eventually_ge_atTop (2 * G / ξ), eventually_ge_atTop (2 / ξ), eventually_ge_atTop (2 * (B - κ) / ξ), eventually_ge_atTop 0] with c h1 h2 h3 c0
  rw [div_le_iff₀ ξ0] at h1 h2 h3
  refine ⟨c * ξ / 2, by linarith, by linarith, ?_, fleet_far fun p hp => ?_⟩
  · refine (fleet_length κ c0 fun p hp => (hL p hp).2).trans (le_of_eq ?_)
    rw [density]
    field_simp
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linarith [mul_le_mul_of_nonneg_left (hL p hp).1 c0]

theorem many_like (κ κ' : ℝ) : (fun c => many L c κ) =O[atTop] fun c => many L c κ' := by
  rcases le_total κ' κ with le | le
  · have k0 : 0 ≤ κ - κ' := by linarith
    refine IsBigO.of_bound 1 ?_
    filter_upwards [many_slid ξ0 hL κ' k0] with c hc
    rw [show κ = κ' + (κ - κ') by ring, ← hc, one_mul]
    exact Cluster.slide_short _ _
  · have k0 : 0 ≤ κ' - κ := by linarith
    refine IsBigO.of_bound (Real.exp (2 * (κ' - κ) * (density L ξ * (density L ξ + 1)))) ?_
    filter_upwards [fleet_fits ξ0 hL κ 1 1, deep ξ0 κ 1] with c ⟨g, _, g1, len, away⟩ hc
    have := ratio_even (density_nonneg ξ0 hL) k0 g1 (fleet c κ L) len fun z hz => by linarith [away z hz]
    rw [fleet_damped k0 fun p hp => by linarith [hc p.1 (hL p hp).1], add_sub_cancel] at this
    exact this

theorem many_size (κ : ℝ) : (fun c => many L c κ) =O[atTop] size (many L) := (many_like ξ0 hL κ 0).norm_right

theorem many_tame (κ : ℝ) : Tame (size (many L)) fun c => many L c κ := fun ℓ _ => by
  obtain ⟨C, G, C0, G1, h⟩ := words_bounded ℓ.length (density_nonneg ξ0 hL)
  refine IsBigO.trans (IsBigO.of_bound C ?_) (many_size ξ0 hL κ)
  filter_upwards [fleet_fits ξ0 hL κ (2 + 4 * ℓ.length) G] with c ⟨g, hg, _, len, away⟩
  exact h g hg _ len away _ (List.length_map _)

/-- The number that belongs to the instant `τ`. -/
noncomputable def tone (L : List (ℂ × ℝ)) (τ : ℝ) : ℂ := (L.map fun p => p.2 * (p.1 + τ * Complex.I)⁻¹).sum

theorem fleet_gain {α : Type*} {l : Filter α} {C : α → ℝ} (hC : Tendsto C l atTop) {T : α → ℝ} {τ : ℝ} (hT : Tendsto T l (𝓝 τ)) (κ ρ : ℝ) : Tendsto (fun c => gain (fleet (C c) κ L) (((C c * T c : ℝ) : ℂ) * Complex.I + ρ)) l (𝓝 (Complex.exp (tone L τ))) := by
  induction L with
  | nil => simpa [fleet, gain, tone] using tendsto_const_nhds
  | cons p L ih =>
    obtain ⟨p1, p2⟩ := hL p List.mem_cons_self
    let w : ℂ := p.1 + τ * Complex.I
    let W : α → ℂ := fun c => p.1 + T c * Complex.I
    have wr : w.re = p.1.re := by simp [w]
    have Wr : ∀ c, (W c).re = p.1.re := fun c => by simp [W]
    have hW : Tendsto W l (𝓝 w) := (((Complex.continuous_ofReal.tendsto τ).comp hT).mul_const Complex.I).const_add p.1
    have w0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at wr; linarith
    have o := compound (inv_far hC hW w0 (κ + ρ - 1)) (count_scale hC hW w0 p2 (κ + ρ - 1))
    rw [tone, List.map_cons, List.sum_cons, Complex.exp_add]
    refine (o.mul (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))).congr' ?_
    filter_upwards [hC.eventually (deep ξ0 κ 1), hC.eventually (deep ξ0 (κ + ρ) 2)] with c hc hc'
    rw [show fleet (C c) κ (p :: L) = knot (C c) κ p ++ fleet (C c) κ L from List.flatMap_cons, gain_append]
    refine congrArg (· * _) ?_
    rw [knot, dif_pos (by linarith [hc p.1 p1] : 1 / 2 < (C c * p.1 + κ : ℂ).re), gain, List.map_replicate, List.prod_replicate]
    congr 1
    have ne : (C c : ℂ) * W c + (κ + ρ - 1) ≠ 0 := fun e => by
      have := congrArg Complex.re e
      have h2 := hc' (W c) (by rw [Wr]; exact p1)
      have e2 : (C c * W c + (κ + ρ - 1) : ℂ).re = (C c * W c + (κ + ρ : ℝ) : ℂ).re - 1 := by simp; ring
      rw [e2, Complex.zero_re] at this
      linarith
    have e3 : ((C c * T c : ℝ) : ℂ) * Complex.I + ρ + (C c * p.1 + κ) = (C c : ℂ) * W c + (κ + ρ - 1) + 1 := by simp only [W]; push_cast; ring
    show 1 + ((C c : ℂ) * W c + (κ + ρ - 1))⁻¹ = (((C c * T c : ℝ) : ℂ) * Complex.I + ρ + (C c * p.1 + κ)) / (((C c * T c : ℝ) : ℂ) * Complex.I + ρ + (C c * p.1 + κ) - 1)
    rw [e3, add_sub_cancel_right]
    field_simp

theorem fleet_loss {α : Type*} {l : Filter α} {C : α → ℝ} (hC : Tendsto C l atTop) {T : α → ℝ} {τ : ℝ} (hT : Tendsto T l (𝓝 τ)) (κ ρ : ℝ) : Tendsto (fun c => loss (fleet (C c) κ L) (((C c * T c : ℝ) : ℂ) * Complex.I + ρ)) l (𝓝 (Complex.exp (-tone L τ))) := by
  induction L with
  | nil => simpa [fleet, loss, tone] using tendsto_const_nhds
  | cons p L ih =>
    obtain ⟨p1, p2⟩ := hL p List.mem_cons_self
    let w : ℂ := p.1 + τ * Complex.I
    let W : α → ℂ := fun c => p.1 + T c * Complex.I
    have wr : w.re = p.1.re := by simp [w]
    have Wr : ∀ c, (W c).re = p.1.re := fun c => by simp [W]
    have hW : Tendsto W l (𝓝 w) := (((Complex.continuous_ofReal.tendsto τ).comp hT).mul_const Complex.I).const_add p.1
    have w0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at wr; linarith
    have g0 := (inv_far hC hW w0 (κ + ρ + 1)).neg
    rw [neg_zero] at g0
    have o := compound g0 (((count_scale hC hW w0 p2 (κ + ρ + 1)).neg).congr fun c => by rw [mul_neg])
    rw [tone, List.map_cons, List.sum_cons, neg_add, Complex.exp_add]
    refine (o.mul (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))).congr' ?_
    filter_upwards [hC.eventually (deep ξ0 κ 1), hC.eventually (deep ξ0 (κ + ρ) 2)] with c hc hc'
    have lap : ∀ (r s : List Right) (y : ℂ), loss (r ++ s) y = loss r y * loss s y := fun r s y => by rw [loss, List.map_append, List.prod_append, loss, loss]
    rw [show fleet (C c) κ (p :: L) = knot (C c) κ p ++ fleet (C c) κ L from List.flatMap_cons, lap]
    refine congrArg (· * _) ?_
    rw [knot, dif_pos (by linarith [hc p.1 p1] : 1 / 2 < (C c * p.1 + κ : ℂ).re), loss, List.map_replicate, List.prod_replicate]
    congr 1
    have ne : (C c : ℂ) * W c + (κ + ρ + 1) ≠ 0 := fun e => by
      have := congrArg Complex.re e
      have h2 := hc' (W c) (by rw [Wr]; exact p1)
      have e2 : (C c * W c + (κ + ρ + 1) : ℂ).re = (C c * W c + (κ + ρ : ℝ) : ℂ).re + 1 := by simp; ring
      rw [e2, Complex.zero_re] at this
      linarith
    have e3 : ((C c * T c : ℝ) : ℂ) * Complex.I + ρ + (C c * p.1 + κ) + 1 = (C c : ℂ) * W c + (κ + ρ + 1) := by simp only [W]; push_cast; ring
    have e4 : ((C c * T c : ℝ) : ℂ) * Complex.I + ρ + (C c * p.1 + κ) = (C c : ℂ) * W c + (κ + ρ + 1) - 1 := by rw [← e3]; ring
    show 1 + -((C c : ℂ) * W c + (κ + ρ + 1))⁻¹ = (((C c * T c : ℝ) : ℂ) * Complex.I + ρ + (C c * p.1 + κ)) / (((C c * T c : ℝ) : ℂ) * Complex.I + ρ + (C c * p.1 + κ) + 1)
    rw [e3, e4]
    field_simp
    ring

/-- What the four operators give. -/
noncomputable def tones (L : List (ℂ × ℝ)) (a b : Bool) (τ : ℝ) : ℂ := if a = b then (if a then Complex.exp (-tone L τ) else Complex.exp (tone L τ)) else 0

/-- What the fourth operator gives is small, evenly for all instants. -/
theorem cross_even (κ : ℝ) {ρ : ℝ} (h : 1 / 2 < ρ) {η : ℝ} (η0 : 0 < η) : ∀ᶠ c in atTop, ∀ t, ‖remove true false (post h t) (many L c κ)‖ ≤ η * ‖many L c (κ - 1)‖ := by
  obtain ⟨G, _, hG⟩ := small_one (density L ξ) η (density_nonneg ξ0 hL) η0
  filter_upwards [fleet_fits ξ0 hL (κ - 1) 3 G, many_slid ξ0 hL (κ - 1) zero_le_one] with c ⟨g, hg, _, len, away⟩ hs t
  rw [sub_add_cancel] at hs
  rw [← hs]
  have m : remove true false (post h t) (slide (ahead 1 zero_le_one) (many L c (κ - 1))) = slide (ahead 1 zero_le_one) (remove true false (shifted (ahead 1 zero_le_one) (post h t)) (many L c (κ - 1))) := lower_move _ _ _ _ _
  rw [m]
  refine (Cluster.slide_short _ _).trans (hG g hg 1 le_rfl _ len (fun z hz => by push_cast; linarith [away z hz]) [_] rfl ⟨?_, trivial⟩)
  show 1 ≤ ((post h t).1 + ((1 : ℝ) : ℂ)).re
  rw [Complex.add_re, Complex.ofReal_re]
  linarith [(post h t).2]

theorem many_cross (κ : ℝ) {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ) : (fun c => remove true false (post h (c * τ)) (many L c κ)) =o[atTop] size (many L) := by
  refine IsLittleO.trans_isBigO (isLittleO_iff.mpr fun η η0 => ?_) (many_size ξ0 hL (κ - 1))
  filter_upwards [cross_even ξ0 hL κ h η0] with c hc using hc _

/-- **Many waves are states with a definite geometry.** -/
theorem many_solid : Solid (many L) (tones L) where
  slid κ _ hk := many_slid ξ0 hL κ hk
  tame := many_tame ξ0 hL
  lasts κ := (many_like ξ0 hL 0 κ).norm_left
  there := Eventually.of_forall fun c => crest_ne _
  sees κ a b ρ h τ := by
    have go : ∀ {f : ℝ → ℂ} {v : ℂ}, Tendsto f atTop (𝓝 v) → (fun c => f c • many L c κ - v • many L c κ) =o[atTop] size (many L) := fun {f v} hf => by
      have z : Tendsto (fun c => f c - v) atTop (𝓝 0) := by simpa using hf.sub_const v
      have := ((isLittleO_one_iff ℝ).mpr z).norm_norm.mul_isBigO (many_size ξ0 hL κ).norm_left
      simp only [norm_one, one_mul] at this
      refine IsLittleO.of_norm_left (this.congr_left fun c => ?_)
      rw [← sub_smul, norm_smul]
    rcases a with _ | _ <;> rcases b with _ | _
    · refine (go (fleet_gain ξ0 hL tendsto_id (tendsto_const_nhds (x := τ)) κ ρ)).congr_left fun c => ?_
      rw [many, down]
      rfl
    · refine (isLittleO_zero _ _).congr_left fun c => ?_
      rw [many, side]
      simp [tones]
    · refine (many_cross ξ0 hL κ h τ).congr_left fun c => ?_
      simp [tones]
    · refine (go (fleet_loss ξ0 hL tendsto_id (tendsto_const_nhds (x := τ)) κ ρ)).congr_left fun c => ?_
      rw [many, last]
      rfl

theorem tones_continuous (a b : Bool) : Continuous (tones L a b) := by
  have t : Continuous (tone L) := by
    unfold tone
    refine continuous_list_sum _ fun p hp => continuous_const.mul (Continuous.inv₀ (by fun_prop) fun τ h => ?_)
    have := congrArg Complex.re h
    simp at this
    linarith [(hL p hp).1]
  unfold tones
  split_ifs
  · exact Complex.continuous_exp.comp t.neg
  · exact Complex.continuous_exp.comp t
  · exact continuous_const

theorem tones_bounded (a b : Bool) (τ : ℝ) : ‖tones L a b τ‖ ≤ Real.exp ((L.map Prod.snd).sum / ξ) := by
  have t : ‖tone L τ‖ ≤ (L.map Prod.snd).sum / ξ := by
    unfold tone
    induction L with
    | nil => simp
    | cons p L ih =>
      obtain ⟨p1, p2⟩ := hL p List.mem_cons_self
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_div]
      refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun q hq => hL q (List.mem_cons_of_mem _ hq)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p2, norm_inv, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left p2 ξ0 (p1.trans ?_)
      have := Complex.re_le_norm (p.1 + τ * Complex.I)
      simpa using this
  have e : ∀ v : ℂ, ‖v‖ = ‖tone L τ‖ → ‖Complex.exp v‖ ≤ Real.exp ((L.map Prod.snd).sum / ξ) := fun v hv => (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hv ▸ t))
  unfold tones
  split_ifs
  · exact e _ (norm_neg _)
  · exact e _ rfl
  · rw [norm_zero]; positivity

omit ξ0 hL in
/-- **The classical metric on the axis**: `e^h` for the one length, `e^{-h}` for the other, and no twist. Here `h` is the sum of the bumps from `Weber`, which is the value of the pulse of Weber and Wheeler on the axis. -/
theorem shaped_tones (a b : Bool) (τ : ℝ) : shaped (tones L) a b τ = if a = b then ((if a then Real.exp (-rise L τ) else Real.exp (rise L τ) : ℝ) : ℂ) else 0 := by
  have re : 2 * (tone L τ).re = rise L τ := by
    induction L with
    | nil => simp [tone, rise]
    | cons p L ih =>
      have r1 : rise (p :: L) τ = 2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re + rise L τ := by rw [rise, List.map_cons, List.sum_cons, rise]
      have t1 : tone (p :: L) τ = p.2 * (p.1 + τ * Complex.I)⁻¹ + tone L τ := by rw [tone, List.map_cons, List.sum_cons, tone]
      rw [r1, t1, Complex.add_re, Complex.re_ofReal_mul, mul_add, ih]
      ring
  have sq : ∀ v : ℂ, conj (Complex.exp v) * Complex.exp v = (Real.exp (2 * v.re) : ℝ) := fun v => by
    rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp, add_comm, Complex.add_conj]
  rw [shaped, Fintype.sum_bool]
  rcases a with _ | _ <;> rcases b with _ | _ <;> simp only [tones, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, map_zero, mul_zero, zero_mul, add_zero, zero_add]
  · rw [sq, re]
  · rw [sq, Complex.neg_re, ← re]
    congr 2
    ring

end solid

section energy

/-- The length of the state is a product over all pairs of waves. -/
theorem crest_pairs (r : List Right) : ‖crest r‖ ^ 2 = (r.map fun z => (r.map fun w => ‖(z.1 + conj w.1) / (z.1 + conj w.1 - 1)‖).prod).prod := by
  have g : ∀ (r : List Right) (y : ℂ), ‖gain r y‖ = (r.map fun w => ‖(y + w.1) / (y + w.1 - 1)‖).prod := fun r y => by
    induction r with
    | nil => simp [gain]
    | cons z r ih => rw [gain_cons, norm_mul, ih, List.map_cons, List.prod_cons]
  have flip : ∀ z w : ℂ, ‖(z + conj w) / (z + conj w - 1)‖ = ‖(conj z + w) / (conj z + w - 1)‖ := fun z w => by
    rw [← RCLike.norm_conj, map_div₀, map_sub, map_add, Complex.conj_conj, map_one]
  induction r with
  | nil => simp [show ‖crest []‖ = 1 from empty_length]
  | cons z r ih =>
    have s : ‖crest (z :: r)‖ ^ 2 = 2 * z.1.re / (2 * z.1.re - 1) * (‖gain r (conj z.1)‖ ^ 2 * ‖crest r‖ ^ 2) := first_sq r z
    have d : ‖(z.1 + conj z.1) / (z.1 + conj z.1 - 1)‖ = 2 * z.1.re / (2 * z.1.re - 1) := by
      rw [Complex.add_conj, show ((2 * z.1.re : ℝ) : ℂ) / (((2 * z.1.re : ℝ) : ℂ) - 1) = ((2 * z.1.re / (2 * z.1.re - 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith [z.2]) (by linarith [z.2]))]
    have row : (r.map fun w => ‖(z.1 + conj w.1) / (z.1 + conj w.1 - 1)‖).prod = ‖gain r (conj z.1)‖ := by
      rw [g]
      exact congrArg List.prod (List.map_congr_left fun w _ => flip _ _)
    have col : (r.map fun w => ‖(w.1 + conj z.1) / (w.1 + conj z.1 - 1)‖).prod = ‖gain r (conj z.1)‖ := by
      rw [g]
      exact congrArg List.prod (List.map_congr_left fun w _ => by rw [add_comm w.1])
    simp only [List.map_cons, List.prod_cons]
    rw [d, row, List.prod_map_mul, col, ← ih, s]
    ring

/-- **The energy of the classical pulse**, in the units that are used here. -/
noncomputable def energy (L : List (ℂ × ℝ)) : ℝ := (L.map fun p => (L.map fun q => p.2 * q.2 * ((p.1 + conj q.1) ^ 2)⁻¹.re).sum).sum

variable {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2)
include ξ0 hL

omit ξ0 hL in
theorem fleet_prod {c κ : ℝ} (h : ∀ p ∈ L, 1 / 2 < (c * p.1 + κ : ℂ).re) (ψ : ℂ → ℝ) : ((fleet c κ L).map fun w => ψ w.1).prod = (L.map fun q => ψ (c * q.1 + κ) ^ ⌊q.2 * c⌋₊).prod := by
  induction L with
  | nil => simp [fleet]
  | cons p L ih =>
    rw [show fleet c κ (p :: L) = knot c κ p ++ fleet c κ L from List.flatMap_cons, List.map_append, List.prod_append, ih fun q hq => h q (List.mem_cons_of_mem _ hq), knot, dif_pos (h p List.mem_cons_self), List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]

/-- What a pair of waves gives for the length. -/
noncomputable def pairing (z w : ℂ) : ℝ := ‖(z + conj w) / (z + conj w - 1)‖

omit ξ0 hL in
theorem many_pairs {c κ : ℝ} (h : ∀ p ∈ L, 1 / 2 < (c * p.1 + κ : ℂ).re) : ‖many L c κ‖ ^ 2 = (L.map fun p => (L.map fun q => pairing (c * p.1 + κ) (c * q.1 + κ) ^ (⌊p.2 * c⌋₊ * ⌊q.2 * c⌋₊)).prod).prod := by
  have one : ∀ z : ℂ, ((fleet c κ L).map fun w => pairing z w.1).prod = (L.map fun q => pairing z (c * q.1 + κ) ^ ⌊q.2 * c⌋₊).prod := fun z => fleet_prod h (pairing z)
  have two := fleet_prod h fun z => (L.map fun q => pairing z (c * q.1 + κ) ^ ⌊q.2 * c⌋₊).prod
  have three : ‖many L c κ‖ ^ 2 = ((fleet c κ L).map fun z => ((fleet c κ L).map fun w => pairing z.1 w.1).prod).prod := crest_pairs _
  simp only [one] at three
  rw [three, two]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  have pw : ∀ (g : ℂ × ℝ → ℝ) (n : ℕ) (l : List (ℂ × ℝ)), (l.map g).prod ^ n = (l.map fun q => g q ^ n).prod := fun g n l => by
    induction l with
    | nil => simp
    | cons q l ih => rw [List.map_cons, List.prod_cons, mul_pow, ih, List.map_cons, List.prod_cons]
  rw [pw]
  refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
  rw [← pow_mul, mul_comm ⌊q.2 * c⌋₊]

omit ξ0 hL in
theorem pairing_eq (p q : ℂ) (κ c : ℝ) : pairing (c * p + κ) (c * q + κ) = ‖((c : ℂ) * (p + conj q) + 2 * κ) / ((c : ℂ) * (p + conj q) + 2 * κ - 1)‖ := by
  have : (c * p + κ + conj (c * q + κ) : ℂ) = c * (p + conj q) + 2 * κ := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  rw [pairing, this]

omit hL in
/-- How a damping changes the part of one pair. -/
theorem pair_ratio (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) {p q : ℂ × ℝ} (p1 : ξ ≤ p.1.re) (p2 : 0 ≤ p.2) (q1 : ξ ≤ q.1.re) (q2 : 0 ≤ q.2) :
    Tendsto (fun c : ℝ => (pairing (c * p.1 + κ) (c * q.1 + κ) / pairing (c * p.1 + (κ + k : ℝ)) (c * q.1 + (κ + k : ℝ))) ^ (⌊p.2 * c⌋₊ * ⌊q.2 * c⌋₊)) atTop (𝓝 (Real.exp (2 * k * (p.2 * q.2 * ((p.1 + conj q.1) ^ 2)⁻¹.re)))) := by
  let w := p.1 + conj q.1
  have wr : ξ + ξ ≤ w.re := by simp only [w]; rw [Complex.add_re, Complex.conj_re]; linarith
  have w0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at wr; linarith
  let a : ℂ := 2 * κ - 1
  let b : ℂ := 2 * (κ + k)
  have g0 : Tendsto (fun c : ℝ => 2 * (k : ℂ) * ((c * w + a)⁻¹ * (c * w + b)⁻¹)) atTop (𝓝 0) := by
    have := ((inv_far (C := fun c => c) tendsto_id tendsto_const_nhds w0 a).mul (inv_far (C := fun c => c) tendsto_id tendsto_const_nhds w0 b)).const_mul (2 * (k : ℂ))
    rwa [mul_zero, mul_zero] at this
  have gn : Tendsto (fun c : ℝ => ((⌊p.2 * c⌋₊ * ⌊q.2 * c⌋₊ : ℕ) : ℂ) * (2 * (k : ℂ) * ((c * w + a)⁻¹ * (c * w + b)⁻¹))) atTop (𝓝 (((2 * k * (p.2 * q.2) : ℝ) : ℂ) * (w ^ 2)⁻¹)) := by
    have := ((count_scale (C := fun c => c) tendsto_id tendsto_const_nhds w0 p2 a).mul (count_scale (C := fun c => c) tendsto_id tendsto_const_nhds w0 q2 b)).const_mul (2 * (k : ℂ))
    rw [show 2 * (k : ℂ) * (p.2 * w⁻¹ * (q.2 * w⁻¹)) = ((2 * k * (p.2 * q.2) : ℝ) : ℂ) * (w ^ 2)⁻¹ by push_cast; rw [pow_two, mul_inv]; ring] at this
    exact this.congr fun c => by push_cast; ring
  have o := (compound g0 gn).norm
  rw [Complex.norm_exp, Complex.re_ofReal_mul] at o
  rw [show 2 * k * (p.2 * q.2 * (w ^ 2)⁻¹.re) = 2 * k * (p.2 * q.2) * (w ^ 2)⁻¹.re by ring]
  refine o.congr' ?_
  filter_upwards [deep (ξ := ξ + ξ) (by linarith) (2 * κ) 2] with c hc
  have h0 := hc w wr
  have e0 : (c * w + (2 * κ : ℝ) : ℂ) = c * w + 2 * κ := by push_cast; ring
  rw [e0] at h0
  have low : ∀ (u : ℂ), 0 < u.re → u ≠ 0 := fun u h e => by rw [e, Complex.zero_re] at h; exact lt_irrefl _ h
  have n1 : (c * w + 2 * κ : ℂ) ≠ 0 := low _ (by linarith)
  have n2 : (c * w + 2 * κ - 1 : ℂ) ≠ 0 := low _ (by rw [Complex.sub_re, Complex.one_re]; linarith)
  have n3 : (c * w + 2 * (κ + k) : ℂ) ≠ 0 := low _ (by
    rw [show (c * w + 2 * (κ + k) : ℂ) = c * w + 2 * κ + ((2 * k : ℝ) : ℂ) by push_cast; ring, Complex.add_re, Complex.ofReal_re]; linarith)
  have n4 : (c * w + 2 * (κ + k) - 1 : ℂ) ≠ 0 := low _ (by
    rw [show (c * w + 2 * (κ + k) - 1 : ℂ) = c * w + 2 * κ + ((2 * k - 1 : ℝ) : ℂ) by push_cast; ring, Complex.add_re, Complex.ofReal_re]; linarith)
  rw [norm_pow, pairing_eq, pairing_eq]
  congr 1
  show _ = ‖(c * w + 2 * κ : ℂ) / (c * w + 2 * κ - 1)‖ / ‖(c * w + 2 * (κ + k : ℝ) : ℂ) / (c * w + 2 * (κ + k : ℝ) - 1)‖
  rw [← norm_div]
  congr 1
  have ea : c * w + a = c * w + 2 * κ - 1 := by simp only [a]; ring
  rw [ea]
  simp only [b]
  push_cast
  field_simp
  ring

omit ξ0 hL in
theorem list_limit {α : Type*} (F : α → ℝ → ℝ) (g : α → ℝ) (k : ℝ) : ∀ l : List α, (∀ q ∈ l, Tendsto (F q) atTop (𝓝 (Real.exp (2 * k * g q)))) → Tendsto (fun c => (l.map fun q => F q c).prod) atTop (𝓝 (Real.exp (2 * k * (l.map g).sum)))
  | [], _ => by simp
  | q :: l, h => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, Real.exp_add]
    exact (h q List.mem_cons_self).mul (list_limit F g k l fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- What a pair of clusters gives for the length, compared with the same pair after a damping. -/
noncomputable def loses (κ k : ℝ) (p q : ℂ × ℝ) (c : ℝ) : ℝ := (pairing (c * p.1 + κ) (c * q.1 + κ) / pairing (c * p.1 + (κ + k : ℝ)) (c * q.1 + (κ + k : ℝ))) ^ (⌊p.2 * c⌋₊ * ⌊q.2 * c⌋₊)

/-- What a pair of clusters gives for the energy. -/
noncomputable def binds (p q : ℂ × ℝ) : ℝ := p.2 * q.2 * ((p.1 + conj q.1) ^ 2)⁻¹.re

omit ξ0 hL in
theorem ratio_pairs {c κ k : ℝ} (h1 : ∀ p ∈ L, 1 / 2 < (c * p.1 + κ : ℂ).re) (h2 : ∀ p ∈ L, 1 / 2 < (c * p.1 + (κ + k : ℝ) : ℂ).re) : (L.map fun p => (L.map fun q => loses κ k p q c).prod).prod = ‖many L c κ‖ ^ 2 / ‖many L c (κ + k)‖ ^ 2 := by
  have dv : ∀ (f g : ℂ × ℝ → ℝ) (l : List (ℂ × ℝ)), (l.map f).prod / (l.map g).prod = (l.map fun q => f q / g q).prod := fun f g l => by
    induction l with
    | nil => simp
    | cons q l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih, mul_div_mul_comm]
  rw [many_pairs h1, many_pairs h2, dv]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  rw [dv]
  exact congrArg List.prod (List.map_congr_left fun q _ => div_pow _ _ _)

/-- How a damping changes the length. -/
theorem damp_ratio (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) : Tendsto (fun c => ‖many L c κ‖ ^ 2 / ‖many L c (κ + k)‖ ^ 2) atTop (𝓝 (Real.exp (2 * k * energy L))) := by
  have row : ∀ p ∈ L, Tendsto (fun c => (L.map fun q => loses κ k p q c).prod) atTop (𝓝 (Real.exp (2 * k * (L.map (binds p)).sum))) := fun p hp =>
    list_limit (loses κ k p) (binds p) k L fun q hq => pair_ratio ξ0 κ hk (hL p hp).1 (hL p hp).2 (hL q hq).1 (hL q hq).2
  have lim := list_limit (fun p c => (L.map fun q => loses κ k p q c).prod) (fun p => (L.map (binds p)).sum) k L row
  have e : energy L = (L.map fun p => (L.map (binds p)).sum).sum := rfl
  rw [e]
  refine Tendsto.congr' ?_ lim
  filter_upwards [deep ξ0 κ 1] with c hc
  have h1 : ∀ p ∈ L, 1 / 2 < (c * p.1 + κ : ℂ).re := fun p hp => by linarith [hc p.1 (hL p hp).1]
  refine ratio_pairs h1 fun p hp => ?_
  have := h1 p hp
  rw [Complex.add_re, Complex.ofReal_re] at this ⊢
  linarith

/-- **The energy is sharp.** To damp the state is the same as to multiply it by a number, up to a rest that gets small. The number belongs to the energy of the classical pulse. -/
theorem damp_number (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) : (fun c => many L c (κ + k) - (Real.exp (-(k * energy L)) : ℂ) • many L c κ) =o[atTop] size (many L) := by
  have H := many_solid ξ0 hL
  have k2 : 0 ≤ k / 2 := by linarith
  let N : ℝ → ℝ → ℝ := fun c κ => ‖many L c κ‖ ^ 2
  have pos : ∀ c κ, 0 < N c κ := fun c κ => pow_pos (crest_ne _) 2
  have R : ∀ k : ℝ, 0 ≤ k → Tendsto (fun c => N c (κ + k) / N c κ) atTop (𝓝 (Real.exp (-(2 * k * energy L)))) := fun k hk => by
    have := (damp_ratio ξ0 hL κ hk).inv₀ (Real.exp_pos _).ne'
    rw [← Real.exp_neg] at this
    exact this.congr fun c => by rw [inv_div]
  let l := Real.exp (-(k * energy L))
  have l2 : Real.exp (-(2 * k * energy L)) = l ^ 2 := by simp only [l]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have l1 : Real.exp (-(2 * (k / 2) * energy L)) = l := by simp only [l]; congr 1; ring
  have t : Tendsto (fun c => N c (κ + k) / N c κ - 2 * l * (N c (κ + k / 2) / N c κ) + l ^ 2) atTop (𝓝 0) := by
    have := (((R k hk).sub ((R (k / 2) k2).const_mul (2 * l))).add_const (l ^ 2))
    rw [l2, l1, show l ^ 2 - 2 * l * l + l ^ 2 = 0 by ring] at this
    exact this
  have sq : ∀ᶠ c in atTop, ‖many L c (κ + k) - (l : ℂ) • many L c κ‖ ^ 2 = (N c (κ + k) / N c κ - 2 * l * (N c (κ + k / 2) / N c κ) + l ^ 2) * N c κ := by
    filter_upwards [H.slid κ k2, H.slid (κ + k / 2) k2] with c h1 h2
    have b1 : (ahead (k / 2) k2).bar = ahead (k / 2) k2 := ahead_bar _
    rw [show κ + k / 2 + k / 2 = κ + k by ring] at h2
    have i : ⟪many L c (κ + k), (l : ℂ) • many L c κ⟫_ℂ = ((l * N c (κ + k / 2) : ℝ) : ℂ) := by
      rw [inner_smul_right, ← h2, slide_inner, b1, h1, inner_self_eq_norm_sq_to_K]
      simp [N]
    have := @norm_sub_sq ℂ _ _ _ _ (many L c (κ + k)) ((l : ℂ) • many L c κ)
    rw [this, i, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have p := (pos c κ).ne'
    show N c (κ + k) - 2 * Complex.re ((l * N c (κ + k / 2) : ℝ) : ℂ) + l ^ 2 * N c κ = _
    rw [Complex.ofReal_re]
    field_simp
  have o : (fun c => ‖many L c (κ + k) - (l : ℂ) • many L c κ‖ ^ 2) =o[atTop] fun c => size (many L) c ^ 2 := by
    refine (((isLittleO_one_iff ℝ).mpr t).mul_isBigO ((many_size ξ0 hL κ).norm_left.pow 2)).congr' ?_ (Eventually.of_forall fun c => one_mul _)
    filter_upwards [sq] with c hc
    exact hc.symm
  exact IsLittleO.of_norm_left (o.of_pow two_ne_zero)

/-- **The curved spacetime, for every observable.** There are many waves, about `ν c` at the point `c ζ` for each pair `(ζ, ν)` in the list `L`. A product of `n` metric entries at the instants `c t₁, …, c tₙ`, each between two dampings by the fixed amount `r > 1/2`, is multiplied by a weight `G` and added up over all choices of the entries and over a label on which the instants and the weight may depend in any way. The label can be the instants themselves. For large `c` this observable, acting on the state, only multiplies it by a number, up to a rest that is small compared with the state. The number is the value of the same observable for the classical metric `diag (e^h, e^{-h})`, times the factor `e^{-2 r E}` for each entry, where `E` is the energy of the classical wave. -/
theorem spacetime {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {n : ℕ} {T : Ω → Fin n → ℝ} (Tm : AEStronglyMeasurable T ν) (free : Free ν T) {r : ℝ} (hr : 1 / 2 < r) (ord : List (Fin n)) (nd : ord.Nodup) (G : Ω → (Fin n → Bool × Bool) → ℂ) (Gi : ∀ B, Integrable (fun t => G t B) ν) :
    Tendsto (fun c => ‖crest (waves c L)‖⁻¹ * ‖(∫ t, ∑ B, G t B • into (meters hr c (entries ord B (T t)) (crest (waves c L))) ∂ν) - ((∫ t, ∑ B, G t B * value (tones L) (entries ord B (T t)) ∂ν) * (Real.exp (-(2 * r * ord.length * energy L)) : ℂ)) • into (crest (waves c L))‖) atTop (𝓝 0) := by
  have r0 : 0 ≤ 2 * r * ord.length := by positivity
  have w := weighed Tm free (many_solid ξ0 hL) hr (tones_continuous ξ0 hL) (tones_bounded ξ0 hL) ord nd G Gi 0
  have d := damp_number ξ0 hL 0 r0
  let v := ∫ t, ∑ B, G t B * value (tones L) (entries ord B (T t)) ∂ν
  have d' : (fun c => v • into (many L c (0 + 2 * r * ord.length) - (Real.exp (-(2 * r * ord.length * energy L)) : ℂ) • many L c 0)) =o[atTop] size (many L) := by
    refine IsLittleO.of_norm_left ((d.norm_left.const_mul_left ‖v‖).congr_left fun c => ?_)
    rw [norm_smul, into.norm_map]
  have s := (w.add d').norm_left.tendsto_div_nhds_zero
  refine s.congr fun c => ?_
  have z : many L c 0 = crest (waves c L) := by rw [many, fleet_zero]
  rw [div_eq_inv_mul, size, z]
  congr 2
  rw [map_sub, map_smul, mul_smul, smul_sub]
  abel
end energy

#print axioms compound
#print axioms inv_scale
#print axioms scale_inv
#print axioms inv_far
#print axioms count
#print axioms count_scale
#print axioms fleet_zero
#print axioms deep
#print axioms fleet_far
#print axioms fleet_length
#print axioms fleet_damped
#print axioms many_slid
#print axioms density_nonneg
#print axioms fleet_fits
#print axioms many_like
#print axioms many_size
#print axioms many_tame
#print axioms fleet_gain
#print axioms fleet_loss
#print axioms cross_even
#print axioms many_cross
#print axioms many_solid
#print axioms tones_continuous
#print axioms tones_bounded
#print axioms shaped_tones
#print axioms crest_pairs
#print axioms fleet_prod
#print axioms many_pairs
#print axioms pairing_eq
#print axioms pair_ratio
#print axioms list_limit
#print axioms ratio_pairs
#print axioms damp_ratio
#print axioms damp_number
#print axioms spacetime
end Fleet
