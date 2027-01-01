import Stationary
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/- **A spacetime with both polarizations is never one with one polarization, and the clocks tell.** The metric on the axis is a product of powers for the first kind, and the exponential of a rational function for the second. The rates of change of their logarithms are both rational. For the first kind it has simple poles, and for the second kind only double ones. So they are never the same. -/
namespace Unlike
open Clocks Proper Definite Twisted Entire Whirl Surds Brinks Priced Weber Pulses Clockrate Readings Untimed Stationary
open Filter Topology
open scoped ComplexConjugate

/-- A quotient of two entire functions, away from the zeros of the lower one. -/
def Quotient (f : ℂ → ℂ) : Prop := ∃ D N : ℂ → ℂ, Differentiable ℂ D ∧ Differentiable ℂ N ∧ (∀ x, ∀ᶠ w in 𝓝[≠] x, D w ≠ 0) ∧ ∀ w, D w ≠ 0 → f w * D w = N w

theorem Quotient.add {f g : ℂ → ℂ} (hf : Quotient f) (hg : Quotient g) : Quotient fun w => f w + g w := by
  obtain ⟨D, N, dD, dN, z, e⟩ := hf
  obtain ⟨D', N', dD', dN', z', e'⟩ := hg
  refine ⟨fun w => D w * D' w, fun w => N w * D' w + N' w * D w, dD.mul dD', (dN.mul dD').add (dN'.mul dD), fun x => ((z x).and (z' x)).mono fun w h => mul_ne_zero h.1 h.2, fun w h => ?_⟩
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  linear_combination D' w * e w h1 + D w * e' w h2

/-- **Two such functions that agree at the positive times agree near every point.** -/
theorem Quotient.same {f g : ℂ → ℂ} (hf : Quotient f) (hg : Quotient g) (h : ∀ τ : ℝ, 0 < τ → f τ = g τ) (x : ℂ) : ∀ᶠ w in 𝓝[≠] x, f w = g w := by
  obtain ⟨D, N, dD, dN, z, e⟩ := hf
  obtain ⟨D', N', dD', dN', z', e'⟩ := hg
  let Q := fun w => N w * D' w - N' w * D w
  have dQ : Differentiable ℂ Q := (dN.mul dD').sub (dN'.mul dD)
  have real : Tendsto (fun τ : ℝ => (τ : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := Complex.continuous_ofReal.tendsto 1
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 1)
      exact fun e => hτ (by exact_mod_cast Set.mem_singleton_iff.mp e)
  have often : ∃ᶠ w in 𝓝[≠] (1 : ℂ), Q w = 0 := by
    refine real.frequently (Eventually.frequently ?_)
    filter_upwards [real.eventually (z 1), real.eventually (z' 1), nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with τ h1 h2 h3
    show N τ * D' τ - N' τ * D τ = 0
    rw [← e τ h1, ← e' τ h2, h τ h3]
    ring
  have all := ((dQ.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 1) often
  filter_upwards [z x, z' x] with w h1 h2
  have q : N w * D' w - N' w * D w = 0 := all (Set.mem_univ w)
  rw [← e w h1, ← e' w h2] at q
  have p : (f w - g w) * (D w * D' w) = 0 := by linear_combination q
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (mul_ne_zero h1 h2))

theorem quotient_of {D N : ℂ → ℂ} (dD : Differentiable ℂ D) (dN : Differentiable ℂ N) (z : ∀ x, ∀ᶠ w in 𝓝[≠] x, D w ≠ 0) : Quotient fun w => N w / D w := ⟨D, N, dD, dN, z, fun _ h => div_mul_cancel₀ _ h⟩

/-- Near every point all other points are different from a given one. -/
theorem others (x y : ℂ) : ∀ᶠ w in 𝓝[≠] x, w ≠ y := by
  by_cases h : x = y
  · subst h
    exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)

/-- `f` has at most a double pole at `x`, and no simple one. -/
def Double (f : ℂ → ℂ) (x : ℂ) : Prop := ∃ C : ℂ, Tendsto (fun w => (w - x) * f w - C / (w - x)) (𝓝[≠] x) (𝓝 0)

theorem Double.add {f g : ℂ → ℂ} {x : ℂ} (hf : Double f x) (hg : Double g x) : Double (fun w => f w + g w) x := by
  obtain ⟨C, h⟩ := hf
  obtain ⟨C', h'⟩ := hg
  refine ⟨C + C', ?_⟩
  have t := h.add h'
  rw [add_zero] at t
  exact t.congr fun w => by ring

/-- The inverse square of a line has a double pole and nothing else. -/
theorem square_double (k p q x : ℂ) (q0 : q ≠ 0) : Double (fun w => k / (p + q * w) ^ 2) x := by
  by_cases h : p + q * x = 0
  · refine ⟨k / q ^ 2, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ x)
    have e : p + q * w = q * (w - x) := by linear_combination h
    have s : w - x ≠ 0 := sub_ne_zero.mpr hw
    rw [e]
    field_simp
    ring
  · refine ⟨0, ?_⟩
    have c : ContinuousAt (fun w => (w - x) * (k / (p + q * w) ^ 2)) x := by
      refine (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div ?_ (pow_ne_zero 2 h))
      fun_prop
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
    rw [sub_self, zero_mul] at t
    exact t.congr fun w => by rw [zero_div, sub_zero]

theorem square_quotient (k p q : ℂ) (q0 : q ≠ 0) : Quotient fun w => k / (p + q * w) ^ 2 := by
  refine quotient_of (D := fun w => (p + q * w) ^ 2) (N := fun _ => k) (by fun_prop) (by fun_prop) fun x => ?_
  filter_upwards [others x (-p / q)] with w hw
  refine pow_ne_zero 2 fun h => hw ?_
  rw [eq_div_iff q0]
  linear_combination h

/-- Twice the rate of change of the height on the axis, for complex times. -/
noncomputable def pulseRate (L : List (ℂ × ℝ)) (w : ℂ) : ℂ := (L.map fun p => (-(2 * p.2 * Complex.I)) / (p.1 + Complex.I * w) ^ 2 + (2 * p.2 * Complex.I) / (conj p.1 + (-Complex.I) * w) ^ 2).sum

theorem pulse_quotient (L : List (ℂ × ℝ)) : Quotient (pulseRate L) := by
  induction L with
  | nil => exact ⟨fun _ => 1, fun _ => 0, by fun_prop, by fun_prop, fun x => Eventually.of_forall fun w => one_ne_zero, fun w _ => by simp [pulseRate]⟩
  | cons p L ih => exact ((square_quotient _ _ _ Complex.I_ne_zero).add (square_quotient _ _ _ (neg_ne_zero.mpr Complex.I_ne_zero))).add ih

theorem pulse_double (L : List (ℂ × ℝ)) (x : ℂ) : Double (pulseRate L) x := by
  induction L with
  | nil => exact ⟨0, tendsto_const_nhds.congr fun w => by simp [pulseRate]⟩
  | cons p L ih => exact ((square_double _ _ _ x Complex.I_ne_zero).add (square_double _ _ _ x (neg_ne_zero.mpr Complex.I_ne_zero))).add ih

theorem pulse_rate {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (τ : ℝ) : HasDerivAt (fun τ : ℝ => ((2 * rise L τ : ℝ) : ℂ)) (pulseRate L τ) τ := by
  induction L with
  | nil =>
    have : (fun τ : ℝ => ((2 * rise [] τ : ℝ) : ℂ)) = fun _ => 0 := funext fun τ => by simp [rise]
    rw [this]
    simpa [pulseRate] using hasDerivAt_const τ (0 : ℂ)
  | cons p L ih =>
    have n : p.1 + Complex.I * τ ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith [hL p List.mem_cons_self]
    have n' : conj p.1 + (-Complex.I) * τ ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith [hL p List.mem_cons_self]
    have line : ∀ k q : ℂ, HasDerivAt (fun w : ℂ => k + q * w) q τ := fun k q => by simpa using ((hasDerivAt_id (τ : ℂ)).const_mul q).const_add k
    have i1 : HasDerivAt (fun τ : ℝ => (p.1 + Complex.I * (τ : ℂ))⁻¹) (-Complex.I / (p.1 + Complex.I * τ) ^ 2) τ := ((line p.1 Complex.I).inv n).comp_ofReal
    have i2 : HasDerivAt (fun τ : ℝ => (conj p.1 + (-Complex.I) * (τ : ℂ))⁻¹) (-(-Complex.I) / (conj p.1 + (-Complex.I) * τ) ^ 2) τ := ((line (conj p.1) (-Complex.I)).inv n').comp_ofReal
    have d := (i1.const_mul (2 * p.2 : ℂ)).add (i2.const_mul (2 * p.2 : ℂ))
    have e : (fun τ : ℝ => ((2 * rise (p :: L) τ : ℝ) : ℂ)) = fun τ : ℝ => (2 * p.2 * (p.1 + Complex.I * τ)⁻¹ + 2 * p.2 * (conj p.1 + (-Complex.I) * τ)⁻¹) + ((2 * rise L τ : ℝ) : ℂ) := by
      funext τ
      have c : (conj p.1 + (-Complex.I) * τ)⁻¹ = conj ((p.1 + τ * Complex.I)⁻¹) := by
        rw [map_inv₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 2
        ring
      have r := Complex.add_conj ((p.1 + τ * Complex.I)⁻¹)
      have s : rise (p :: L) τ = 2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re + rise L τ := by simp [rise]
      rw [c, s, mul_comm Complex.I]
      push_cast at r ⊢
      linear_combination (-2 * (p.2 : ℂ)) * r
    rw [e]
    refine (d.add (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))).congr_deriv ?_
    rw [pulseRate, pulseRate, List.map_cons, List.sum_cons]
    ring

/-- The same for the waves with both polarizations. -/
noncomputable def turnRate (k A B : ℝ) (w : ℂ) : ℂ := 4 * w / (w ^ 2 + k) + (-(2 * w) / (A ^ 2 + w ^ 2) + -(2 * w) / (B ^ 2 + w ^ 2))

theorem away {k : ℝ} (k0 : 0 < k) (x : ℂ) : ∀ᶠ w in 𝓝[≠] x, w ^ 2 + (k : ℂ) ≠ 0 := by
  filter_upwards [others x (√k * Complex.I), others x (-(√k * Complex.I))] with w h1 h2 h
  have s : ((√k : ℝ) : ℂ) ^ 2 = k := by exact_mod_cast Real.sq_sqrt k0.le
  have e : (w - √k * Complex.I) * (w + √k * Complex.I) = 0 := by linear_combination h + s * (-Complex.I ^ 2) - k * Complex.I_sq
  rcases mul_eq_zero.mp e with e | e
  · exact h1 (sub_eq_zero.mp e)
  · exact h2 (eq_neg_of_add_eq_zero_left e)

theorem turn_quotient {k A B : ℝ} (k0 : 0 < k) (A0 : 0 < A) (B0 : 0 < B) : Quotient (turnRate k A B) := by
  have sq : ∀ {C : ℝ}, 0 < C → ∀ x, ∀ᶠ w : ℂ in 𝓝[≠] x, (C : ℂ) ^ 2 + w ^ 2 ≠ 0 := fun {C} C0 x => by
    filter_upwards [away (k := C ^ 2) (by positivity) x] with w h
    rw [add_comm]
    exact_mod_cast h
  exact (quotient_of (D := fun w => w ^ 2 + (k : ℂ)) (N := fun w => 4 * w) (by fun_prop) (by fun_prop) (away k0)).add
    ((quotient_of (D := fun w => (A : ℂ) ^ 2 + w ^ 2) (N := fun w => -(2 * w)) (by fun_prop) (by fun_prop) (sq A0)).add
      (quotient_of (D := fun w => (B : ℂ) ^ 2 + w ^ 2) (N := fun w => -(2 * w)) (by fun_prop) (by fun_prop) (sq B0)))

/-- It has a simple pole. -/
theorem turn_simple {k A B : ℝ} (A0 : 0 < A) (hk : A ^ 2 < k) (hB : A ^ 2 < B ^ 2) : Tendsto (fun w => (w - A * Complex.I) * turnRate k A B w) (𝓝[≠] (A * Complex.I)) (𝓝 (-1)) := by
  have x2 : (A * Complex.I : ℂ) ^ 2 = -(A : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  have n1 : (A * Complex.I : ℂ) ^ 2 + k ≠ 0 := by
    rw [x2]
    have : (-A ^ 2 + k : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have n2 : (B : ℂ) ^ 2 + (A * Complex.I : ℂ) ^ 2 ≠ 0 := by
    rw [x2]
    have : (B ^ 2 + -A ^ 2 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have n3 : (A * Complex.I + A * Complex.I : ℂ) ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (by exact_mod_cast A0.ne') Complex.I_ne_zero)
  have c : ContinuousAt (fun w : ℂ => (w - A * Complex.I) * (4 * w / (w ^ 2 + k) + -(2 * w) / (B ^ 2 + w ^ 2)) + -(2 * w) / (w + A * Complex.I)) (A * Complex.I) := by
    refine ContinuousAt.add (ContinuousAt.mul (by fun_prop) (ContinuousAt.add (ContinuousAt.div (by fun_prop) (by fun_prop) n1) (ContinuousAt.div (by fun_prop) (by fun_prop) n2))) (ContinuousAt.div (by fun_prop) (by fun_prop) n3)
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {(A * Complex.I : ℂ)}ᶜ))
  have v : ((A * Complex.I : ℂ) - A * Complex.I) * (4 * (A * Complex.I) / ((A * Complex.I) ^ 2 + k) + -(2 * (A * Complex.I)) / (B ^ 2 + (A * Complex.I) ^ 2)) + -(2 * (A * Complex.I)) / (A * Complex.I + A * Complex.I) = -1 := by
    rw [sub_self, zero_mul, zero_add, ← two_mul, neg_div, div_self (by rwa [← two_mul] at n3)]
  rw [v] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin, others (A * Complex.I) (-(A * Complex.I))] with w (h1 : w ≠ A * Complex.I) h2
  have s1 : w - A * Complex.I ≠ 0 := sub_ne_zero.mpr h1
  have s2 : w + A * Complex.I ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
  have f : (A : ℂ) ^ 2 + w ^ 2 = (w - A * Complex.I) * (w + A * Complex.I) := by linear_combination (A : ℂ) ^ 2 * (Complex.I_sq)
  have g : (w - A * Complex.I) * (-(2 * w) / (A ^ 2 + w ^ 2)) = -(2 * w) / (w + A * Complex.I) := by
    rw [f]
    field_simp
  rw [turnRate]
  linear_combination -g

/-- **The two kinds of waves never have the same metric on the axis**, not even for all positive times only. -/
theorem kinds {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) : ¬ ∀ τ, 0 ≤ τ → rise L τ = Real.log (shape α ν false false τ) := fun h => by
  have f0 := force_pos α0 ν0
  let B := α + 2 * ν
  let k := B ^ 2 + B * force α ν
  have B0 : 0 < B := by positivity
  have AB : α < B := by show α < α + 2 * ν; linarith
  have hB : α ^ 2 < B ^ 2 := pow_lt_pow_left₀ AB α0.le two_ne_zero
  have hk : α ^ 2 < k := by have := mul_pos B0 f0; show _ < B ^ 2 + B * force α ν; linarith
  have k0 : 0 < k := by positivity
  have log : ∀ τ : ℝ, 2 * Real.log (shape α ν false false τ) = 2 * Real.log (τ ^ 2 + k) - Real.log (α ^ 2 + τ ^ 2) - Real.log (B ^ 2 + τ ^ 2) := fun τ => by
    have e : 2 * Real.log (shape α ν false false τ) = Real.log (shape α ν false false τ ^ 2) := by rw [Real.log_pow]; norm_num
    rw [e, shape_sq, show (α + 2 * ν) ^ 2 + τ ^ 2 + (α + 2 * ν) * force α ν = τ ^ 2 + k by simp only [k, B]; ring, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have rate : ∀ τ : ℝ, HasDerivAt (fun τ => 2 * Real.log (shape α ν false false τ)) (4 * τ / (τ ^ 2 + k) + (-(2 * τ) / (α ^ 2 + τ ^ 2) + -(2 * τ) / (B ^ 2 + τ ^ 2))) τ := fun τ => by
    have s : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    have d := (((s.add_const k).log (by positivity)).const_mul 2).sub ((s.const_add (α ^ 2)).log (by positivity)) |>.sub ((s.const_add (B ^ 2)).log (by positivity))
    rw [show (fun τ => 2 * Real.log (shape α ν false false τ)) = _ from funext log]
    refine d.congr_deriv ?_
    ring
  have agree : ∀ τ : ℝ, 0 < τ → pulseRate L τ = turnRate k α B τ := fun τ τ0 => by
    have a := (rate τ).ofReal_comp
    have b : HasDerivAt (fun τ : ℝ => ((2 * Real.log (shape α ν false false τ) : ℝ) : ℂ)) (pulseRate L τ) τ := (pulse_rate hL τ).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds τ0] with s hs
      rw [h s hs.le])
    rw [b.unique a, turnRate]
    push_cast
    ring
  have near := (pulse_quotient L).same (turn_quotient k0 α0 B0) agree (α * Complex.I)
  obtain ⟨C, hC⟩ := pulse_double L (α * Complex.I)
  have t := (turn_simple α0 hk hB).sub (hC.congr' (near.mono fun w e => by rw [e]))
  have t' : Tendsto (fun w => C / (w - α * Complex.I)) (𝓝[≠] (α * Complex.I)) (𝓝 (-1)) := by
    rw [sub_zero] at t
    exact t.congr fun w => by ring
  have zero : Tendsto (fun w : ℂ => w - α * Complex.I) (𝓝[≠] (α * Complex.I)) (𝓝 0) := by
    have c : ContinuousAt (fun w : ℂ => w - α * Complex.I) (α * Complex.I) := by fun_prop
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {(α * Complex.I : ℂ)}ᶜ))
    rwa [sub_self] at this
  have m := zero.mul t'
  rw [zero_mul] at m
  have c0 : C = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ α * Complex.I)
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hw)])) m
  rw [c0] at t'
  simp only [zero_div] at t'
  exact absurd (tendsto_nhds_unique t' tendsto_const_nhds) (by norm_num)

section pairs
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) {Q : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hQ : ∀ p ∈ Q, ξ ≤ p.1.re ∧ 0 ≤ p.2)
include α0 ν0 ξ0 hQ

/-- **No match of the moments makes the clocks of the two kinds of spacetimes agree.** -/
theorem no_match : ¬ ∃ θ : ℝ → ℝ, ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper (tall Q) (quick Q) ρ (θ T) = proper (Entire.height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) ρ T := fun ⟨_, h⟩ =>
  kinds α0 ν0 (positive ξ0 hQ) (relations_same (turned_ends α0 ν0) (train_ends (positive ξ0 hQ)) h).2.2.1

/-- **A clock tells a spacetime with both polarizations from one with pulses.** -/
theorem told_kinds : Superposed.Told (Entire.height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) (tall Q) (quick Q) := by
  by_contra h
  simp only [Superposed.Told] at h
  push_neg at h
  exact no_match α0 ν0 ξ0 hQ ⟨id, fun ρ r T t => (h ρ r T t).symm⟩

variable {b : ℝ} (hb : 1 / 2 < b)

/-- The two states, and what the observables find in them. -/
theorem both_known (k : Bool) : Known (if k then Regained.states α ν else train Q) (if k then Rated.axial α ν else Firm.shaped (Fleet.tones Q)) (if k then Priced.worth α ν else Fleet.energy Q)
    (if k then Entire.height α ν else tall Q) (if k then fun τ ρ => Tempo.tempo α ν ρ τ else quick Q) := by
  cases k
  exacts [train_known ξ0 hQ, turned_known α0 ν0]

/-- **In a superposition of the two some clock loses its time.** -/
theorem loses_kinds : Chosen.Loses hb fun k => if k then Regained.states α ν else train Q := Chosen.undecided_true (both_known α0 ν0 ξ0 hQ) (told_kinds α0 ν0 ξ0 hQ) hb

/-- **The readings of two clocks tell the two apart without any time.** -/
theorem tells_kinds : Tells hb (fun k => if k then Regained.states α ν else train Q) (Entire.height α ν) fun τ ρ => Tempo.tempo α ν ρ τ := readings_tell (both_known α0 ν0 ξ0 hQ) (no_match α0 ν0 ξ0 hQ) hb

/-- **The same law, two unchanging states, one of each kind, and different relations between the clocks.** -/
theorem differ_kinds : Differ hb (fun k => if k then Regained.states α ν else train Q) (Entire.height α ν) fun τ ρ => Tempo.tempo α ν ρ τ := still_differ (both_known α0 ν0 ξ0 hQ) (no_match α0 ν0 ξ0 hQ) hb
end pairs

#print axioms Quotient.add
#print axioms Quotient.same
#print axioms quotient_of
#print axioms others
#print axioms Double.add
#print axioms square_double
#print axioms square_quotient
#print axioms pulse_quotient
#print axioms pulse_double
#print axioms pulse_rate
#print axioms away
#print axioms turn_quotient
#print axioms turn_simple
#print axioms kinds
#print axioms no_match
#print axioms told_kinds
#print axioms both_known
#print axioms loses_kinds
#print axioms tells_kinds
#print axioms differ_kinds
end Unlike
