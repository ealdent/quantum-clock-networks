import Timeandchange

/- **The unchanging state fixes the pace of its own time.** The course of the light is prescribed by its frequencies: after the time `t` the wave `k` has turned by `f k * t`. Could one also let all waves turn `s` times as fast and call this the time? Then the light goes through the same moments, only faster. `paces` compares the two courses at one moment. If the matter follows Schrödinger's equation in both, up to a rest, then the energy and the force hardly do anything to its state, or `s` is near one. But the matter must change (`Timeandchange.all_change`). So with a wrong pace the rest has at least a fixed size (`wrong_pace`), while with the right pace it goes to zero with the strength of single quanta (`own_pace`). -/
namespace Ownpace
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
open Friedmann (step)
open Standstill (acts)
open Portrait (area)
open Asklight (push seen rest)
open Lightclock (Timeless turned)
open OneTime (turn turn_norm turn_add)
open Waveclocks (Field beside)
open Populated (sizes)
open Anymatter (floor)
open Strongstate (later)
open Pairsums Lightforce Reallight Onedipole Weaklight Weakuniverse Zeroenergy Timeandchange
open Courses Meanbound Bodycourse Drifting Answered Litbody

universe u

section course
variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r r' : Ω → W} {E E' g g' s T y a : ℝ} {h : W →L[ℂ] W}

omit [CompleteSpace W] in
theorem rest_small (a b : W) : ‖Complex.I • step a b - Complex.I • step b a‖ ≤ 2 * (‖b‖ * ‖a‖) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  have b1 := step_small a b
  have b2 := step_small b a
  linarith

/-- **Two paces at one moment.** The same matter follows Schrödinger's equation along the course `τ` with the rest `r`, and along the course that is `s` times as fast with the rest `r'`. Then the two rests are at least as large as what energy and force do to the state, times the difference of the paces. -/
theorem paces (C : Course μ τ R F x r E g) (C' : Course μ (fun t => τ (s * t)) R F x r' E' g') (law : Law R h) (self : adjoint h = h) (z : Ω) :
    |1 - s| * ‖acts (h + F z) (own (x z))‖ ≤ 2 * |s| * (‖x z‖ * ‖r z‖) + 2 * (‖x z‖ * ‖r' z‖) := by
  have d := own_moves C law self z (s * 0)
  have d' := own_moves C' law self z 0
  have k := d.scomp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul s))
  have e := d'.unique k
  simp only [mul_zero, C.start, mul_one] at e
  have p : (1 - s) • (Complex.I • acts (h + F z) (own (x z))) = (Complex.I • step (r' z) (x z) - Complex.I • step (x z) (r' z)) - s • (Complex.I • step (r z) (x z) - Complex.I • step (x z) (r z)) := by
    rw [smul_add, neg_smul, smul_neg] at e
    rw [sub_smul, one_smul]
    generalize s • (Complex.I • acts (h + F z) (own (x z))) = Y at e ⊢
    generalize s • (Complex.I • step (r z) (x z) - Complex.I • step (x z) (r z)) = B at e ⊢
    generalize Complex.I • step (r' z) (x z) - Complex.I • step (x z) (r' z) = A at e ⊢
    rw [eq_comm, neg_add_eq_sub, neg_add_eq_sub, sub_eq_sub_iff_add_eq_add] at e
    rw [sub_eq_sub_iff_add_eq_add, add_comm]
    exact e
  have n := congrArg norm p
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Complex.norm_I, one_mul] at n
  rw [n]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have r1 := mul_le_mul_of_nonneg_left (rest_small (r z) (x z)) (abs_nonneg s)
  have r2 := rest_small (r' z) (x z)
  linarith

/-- The mean of the state times a rest. -/
theorem rest_times (C : Course μ τ R F x r E g) (mx : StronglyMeasurable x) (g0 : 0 ≤ g) : ∫⁻ z, ENNReal.ofReal (‖x z‖ * ‖r z‖) ∂μ ≤ ENNReal.ofReal g := by
  have e := C.small.1.ae_eq_mk
  have sm : Atmost μ (fun z => ‖C.small.1.mk r z‖ ^ 2) (g ^ 2) := by
    refine (lintegral_congr_ae ?_).trans_le (atmost_of_integral ((memLp_two_iff_integrable_sq_norm C.small.1).mp C.small) (fun z => by positivity) C.rest)
    filter_upwards [e] with z hz
    rw [← hz]
  have base := (cs mx.norm.measurable C.small.1.stronglyMeasurable_mk.norm.measurable (fun z => norm_nonneg _) (fun z => norm_nonneg _) (weight C) sm).weaken (le_of_eq (by rw [Real.sqrt_one, one_mul, Real.sqrt_sq g0]))
  refine (lintegral_congr_ae ?_).trans_le base
  filter_upwards [e] with z hz
  rw [← hz]

/-- **All moments together.** -/
theorem paces_mean (C : Course μ τ R F x r E g) (C' : Course μ (fun t => τ (s * t)) R F x r' E' g') (law : Law R h) (self : adjoint h = h) (mx : StronglyMeasurable x) (mr : StronglyMeasurable r) (g0 : 0 ≤ g) (g0' : 0 ≤ g') (s1 : s ≠ 1) :
    Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖) (2 * (|s| * g + g') / |1 - s|) := by
  have p : 0 < |1 - s| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm s1))
  have b1 := rest_times C mx g0
  have b2 := rest_times C' mx g0'
  have m1 : Measurable fun z => ‖x z‖ * ‖r z‖ := mx.norm.measurable.mul mr.norm.measurable
  have k1 : ∫⁻ z, ENNReal.ofReal (2 * |s| / |1 - s| * (‖x z‖ * ‖r z‖)) ∂μ ≤ ENNReal.ofReal (2 * |s| / |1 - s| * g) := Atmost.const_mul b1 (by positivity)
  have k2 : ∫⁻ z, ENNReal.ofReal (2 / |1 - s| * (‖x z‖ * ‖r' z‖)) ∂μ ≤ ENNReal.ofReal (2 / |1 - s| * g') := Atmost.const_mul b2 (by positivity)
  have tot : Atmost μ (fun z => 2 * |s| / |1 - s| * (‖x z‖ * ‖r z‖) + 2 / |1 - s| * (‖x z‖ * ‖r' z‖)) (2 * |s| / |1 - s| * g + 2 / |1 - s| * g') := Atmost.add k1 k2 (m1.const_mul _) (by positivity) (by positivity)
  refine (tot.weaken (le_of_eq (by ring))).mono fun z => ?_
  have q := paces C C' law self z
  rw [mul_comm, ← le_div_iff₀ p] at q
  exact q.trans (le_of_eq (by ring))

/-- **How much the state changes, by what energy and force do to it.** -/
theorem changes_by [SFinite μ] (C : Course μ τ R F x r E g) (law : Law R h) (self : adjoint h = h) (flow : Measurable fun p : ℝ × Ω => τ p.1 p.2) (mx : StronglyMeasurable x) (mr : StronglyMeasurable r) (mF : StronglyMeasurable F) (g0 : 0 ≤ g) (a0 : 0 ≤ a) (small : Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖) a) : Hardly μ τ x T (T * (a + 2 * g)) := fun u u0 uT => by
  have mα := force_meas h mx mF
  have mρ : Measurable fun z => 2 * (‖x z‖ * ‖r z‖) := (mx.norm.measurable.mul mr.norm.measurable).const_mul 2
  have mb : Measurable fun z => ‖acts (h + F z) (own (x z))‖ + 2 * (‖x z‖ * ‖r z‖) := mα.add mρ
  have each : Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖ + 2 * (‖x z‖ * ‖r z‖)) (a + 2 * g) := small.add (Atmost.const_mul (rest_times C mx g0) zero_le_two) mα a0 (by positivity)
  refine Atmost.weaken ?_ (mul_le_mul_of_nonneg_right uT (by positivity : 0 ≤ a + 2 * g))
  refine over_time (b := fun v z => ‖acts (h + F (τ v z)) (own (x (τ v z)))‖ + 2 * (‖x (τ v z)‖ * ‖r (τ v z)‖)) u0 (mb.comp flow) (fun v _ => (Atmost.comp (C.keeps v) mb).mpr each) fun z => ?_
  have k := grow u0 (fun v => own_moves C law self z v) (b := fun v => ‖acts (h + F (τ v z)) (own (x (τ v z)))‖ + 2 * (‖x (τ v z)‖ * ‖r (τ v z)‖)) fun v => by
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (rest_small _ _))
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  simp only [C.start] at k
  exact k

/-- **A wrong pace costs.** The state changes by more than `y` in the time `T`. Then Schrödinger's equation with the pace `s` has a rest `g'` that is at least as large as this inequality says. -/
theorem pace_costs [SFinite μ] (C : Course μ τ R F x r E g) (C' : Course μ (fun t => τ (s * t)) R F x r' E' g') (law : Law R h) (self : adjoint h = h) (flow : Measurable fun p : ℝ × Ω => τ p.1 p.2) (mx : StronglyMeasurable x) (mr : StronglyMeasurable r) (mF : StronglyMeasurable F) (g0 : 0 ≤ g) (g0' : 0 ≤ g') (T0 : 0 < T) (moves : ¬ Hardly μ τ x T y) :
    |1 - s| * (y / T - 2 * g) ≤ 2 * (|s| * g + g') := by
  by_cases s1 : s = 1
  · rw [s1, sub_self, abs_zero, zero_mul]
    positivity
  have p : 0 < |1 - s| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm s1))
  by_contra no
  refine moves fun u u0 uT => (changes_by C law self flow mx mr mF g0 (by positivity) (paces_mean C C' law self mx mr g0 g0' s1) u u0 uT).weaken ?_
  have k := (not_le.mp no).le
  rw [← div_le_iff₀' p] at k
  have := mul_le_mul_of_nonneg_left (by linarith : 2 * (|s| * g + g') / |1 - s| + 2 * g ≤ y / T) T0.le
  rwa [mul_div_cancel₀ _ T0.ne'] at this

end course

variable {κ : Type u} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

omit [Fintype κ] [DecidableEq κ] in
/-- If all waves turn `s` times as fast, the light goes `s` times as fast through the same moments. -/
theorem faster (f : κ → ℝ) (s : ℝ) : turned (fun k => s * f k) = fun t => turned f (s * t) := funext fun t => funext fun z => funext fun k => by
  unfold turned
  congr 2
  ring

/-- **The matter obeys Schrödinger's equation in the light with the frequencies `f'`, up to a rest of the size `δ`.** The rest is any function of the light with a mean square of at most `δ ^ 2`, and the phase may turn with any energy. -/
def Follows (f' : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (d : W →L[ℂ] W) (r : κ → ℝ) (Φ : (κ →₀ ℕ) → W) (δ : ℝ) : Prop := ∃ (r' : (κ → ℂ) → W) (E' : ℝ), Course (area κ) (turned f') R (push fun k => (r k : ℂ) • d) (seen Φ) r' E' δ

/-- **In every solution with weak quanta and a field of a fixed size a wrong pace costs.** -/
theorem all_paces {l G T y δ s E : ℝ} {ρ : κ → ℝ} {h d : W →L[ℂ] W} {Φ : (κ →₀ ℕ) → W} (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (self : adjoint h = h) (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (true_ : Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ) (g0 : 0 ≤ l * G) (hg : ∑ k, ‖((l * ρ k : ℝ) : ℂ) • d‖ ^ 2 ≤ (l * G) ^ 2) (T0 : 0 < T) (small : l * G ≤ y / (8 * T)) (moves : ¬ Hardly (area κ) (turned f) (seen Φ) T y) (δ0 : 0 ≤ δ) (follows : Follows (fun k => s * f k) R d (fun k => l * ρ k) Φ δ) : y / (4 * T) * |1 - s| - l * G ≤ δ := by
  obtain ⟨r', E', C'⟩ := follows
  have C := Lightclock.light_course (g := l * G) one true_ hg
  rw [faster] at C'
  have mF : StronglyMeasurable (push fun k => ((l * ρ k : ℝ) : ℂ) • d) := by
    have c : Continuous (push fun k => ((l * ρ k : ℝ) : ℂ) • d) := by unfold push; fun_prop
    exact c.stronglyMeasurable
  have k := pace_costs C C' (forward group hh) self (Lighttime.turned_both f).measurable (seen_meas one.summable) (rest_meas _ one.summable) mF g0 δ0 T0 moves
  have sa : |s| ≤ 1 + |1 - s| := by
    have := abs_sub_abs_le_abs_sub s 1
    rw [abs_one, abs_sub_comm] at this
    linarith
  have q0 := abs_nonneg (1 - s)
  have k1 := mul_le_mul_of_nonneg_right sa g0
  have k2 := mul_le_mul_of_nonneg_left small q0
  have e : y / (8 * T) = y / T / 8 := by field_simp
  have e' : y / (4 * T) = y / T / 4 := by field_simp
  rw [e] at k2
  rw [e']
  nlinarith

/-- **The unchanging state fixes the pace of its time.** In the solutions of `Timeandchange.time_from_light` the matter follows Schrödinger's equation in the light with the true frequencies, and the rest is at most `l * G`, so it goes to zero with the strength `l` of single quanta. If all frequencies are multiplied by a number `s`, the rest is at least `c * |1 - s| - l * G`, where `c > 0` does not depend on `l`. This holds for every `s`, also for a time that runs backwards. -/
theorem own_pace [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ c y T G l₀ : ℝ, 0 < c ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shown f R d (fun k => l * ρ k) E Φ (l * G) T y ∧
      Follows f R d (fun k => l * ρ k) Φ (l * G) ∧ ∀ s δ, 0 ≤ δ → Follows (fun k => s * f k) R d (fun k => l * ρ k) Φ δ → c * |1 - s| - l * G ≤ δ := by
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, states⟩ := weak_states pos diff cont group d ρ some
  have self := self_energy cont group hh
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh self sym apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) (g₀ := min g₀ (y / (8 * T))) y0 T0 (lt_min g₀0 (by positivity)) (Real.sqrt_nonneg _) l₀0
  refine ⟨y / (4 * T), y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, by positivity, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, -, true_, st⟩ := states l l0 e1
  have g0 := mul_nonneg l0.le (Real.sqrt_nonneg (∑ k, (ρ k * ‖d‖) ^ 2))
  have moves := change l l0 e2 (e3.trans (min_le_left _ _)) E Φ true_ st
  exact ⟨E, Φ, shown cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym st.one true_ g0 (single_le l ρ le_rfl) y0 moves e4, ⟨_, E, Lightclock.light_course st.one true_ (single_le l ρ le_rfl)⟩, fun s δ δ0 follows => all_paces group hh self st.one true_ g0 (single_le l ρ le_rfl) T0 (e3.trans (min_le_right _ _)) moves δ0 follows⟩

omit [Fintype κ] [DecidableEq κ] in
/-- The law of the universe, seen from the matter at one size. -/
theorem back_floor (e : ℝ) (i : ℕ) (t : ℝ) (v : Field Unit W) : adjoint (floor i) ((sizes (later e R) t).symm v) = turn ((e - 2 * i) * t) • (R t).symm (adjoint (floor (Q := W) i) v) := by
  have one : turn (-((e - 2 * i) * t)) * turn ((e - 2 * i) * t) = 1 := by rw [← turn_add, add_neg_cancel]; simp [turn]
  refine ext_inner_left ℂ fun w => ?_
  have k := size_back (R := R) e i t (R t w)
  rw [LinearIsometryEquiv.symm_apply_apply] at k
  have k' : floor i w = turn (-((e - 2 * i) * t)) • (sizes (later e R) t).symm (floor i (R t w)) := by rw [k, smul_smul, one, one_smul]
  have c : (starRingEnd ℂ) (turn (-((e - 2 * i) * t))) = turn ((e - 2 * i) * t) := by
    rw [turn, turn, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [adjoint_inner_right, k', inner_smul_left, LinearIsometryEquiv.inner_map_map, c, inner_smul_right, ← adjoint_inner_right]
  congr 1
  exact ((R t).inner_map_eq_flip w _).trans rfl

/-- **What holds for the matter in the universe holds for the matter without the size.** -/
theorem follows_floor {f' r : κ → ℝ} {d : W →L[ℂ] W} {e δ : ℝ} {i : ℕ} {Φ : (κ →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (F : Follows f' (sizes (later e R)) (beside (κ := Unit) d) r (fun n => floor i (Φ n)) δ) : Follows f' R d r Φ δ := by
  obtain ⟨r', E', C⟩ := F
  have small : ∀ v, ‖adjoint (floor (Q := W) i) v‖ ≤ ‖v‖ := fun v => by
    have a : ‖floor (Q := W) i‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun w => by rw [Zeroenergy.floor_norm, one_mul]
    have b := le_opNorm (adjoint (floor (Q := W) i)) v
    rw [LinearIsometryEquiv.norm_map] at b
    exact b.trans (mul_le_of_le_one_left (norm_nonneg _) a)
  have mem : MemLp (fun z => adjoint (floor (Q := W) i) (r' z)) 2 (area κ) := (adjoint (floor (Q := W) i)).comp_memLp' C.small
  have sn := Asklight.seen_norm one.summable
  refine ⟨fun z => adjoint (floor i) (r' z), E' - (e - 2 * i), ⟨C.keeps, C.start, C.goes, Lightclock.push_sym _, sn.1, sn.2.trans one.tsum_eq, mem, le_trans (integral_mono ((memLp_two_iff_integrable_sq_norm mem.1).mp mem) ((memLp_two_iff_integrable_sq_norm C.small.1).mp C.small) fun z => pow_le_pow_left₀ (norm_nonneg _) (small _) 2) C.rest, fun z t => ?_⟩⟩
  have k := ((adjoint (floor (Q := W) i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (C.moves z t)
  have al : ∀ t, turn ((e - 2 * i) * t) * turn (-E' * t) = turn (-(E' - (e - 2 * i)) * t) := fun t => by rw [← turn_add]; congr 1; ring
  have p : ∀ w, push (fun k => (r k : ℂ) • beside (κ := Unit) d) z (floor i w) = floor i (push (fun k => (r k : ℂ) • d) z w) := fun w => by rw [← does_smul, push_floor]
  have left : (fun t => (R t).symm (along (turned f') (seen Φ) (E' - (e - 2 * i)) z t)) = fun t => adjoint (floor (Q := W) i) ((sizes (later e R) t).symm (along (turned f') (seen fun n => floor i (Φ n)) E' z t)) := funext fun t => by
    rw [back_floor, along, along, seen_floor one.summable, map_smul, map_smul, map_smul, floor_undo, smul_smul, al]
  rw [left]
  refine k.congr_deriv ?_
  show adjoint (floor (Q := W) i) (-Complex.I • _) = _
  have p' : push (fun k => (r k : ℂ) • beside (κ := Unit) d) (turned f' t z) (floor i (seen Φ (turned f' t z))) = floor i (push (fun k => (r k : ℂ) • d) (turned f' t z) (seen Φ (turned f' t z))) := by rw [← does_smul, push_floor]
  rw [map_smul, back_floor, map_add, along, along, seen_floor one.summable, map_smul, p', map_smul, map_smul, map_smul, floor_undo, ← smul_add, map_smul, smul_smul (turn ((e - 2 * i) * t)) (turn (-E' * t)), al, ← smul_add, map_smul]

/-- **The same in the closed universe with the energy zero.** The one state that never changes says how fast its time runs. With the true frequencies of the light the rest in Schrödinger's equation is at most `l * G`. With all frequencies multiplied by `s` it is at least `c * |1 - s| - l * G`. -/
theorem pace_in_universe [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ c y T G l₀ : ℝ, 0 < c ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside d) (fun k => l * ρ k) 0 Ψ (l * G) T y ∧
      Follows f (sizes (later e R)) (beside d) (fun k => l * ρ k) Ψ (l * G) ∧ ∀ s δ, 0 ≤ δ → Follows (fun k => s * f k) (sizes (later e R)) (beside d) (fun k => l * ρ k) Ψ δ → c * |1 - s| - l * G ≤ δ := by
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, states⟩ := weak_universe pos diff cont group d ρ some
  have self := self_energy cont group hh
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh self sym apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) (g₀ := min g₀ (y / (8 * T))) y0 T0 (lt_min g₀0 (by positivity)) (Real.sqrt_nonneg _) l₀0
  refine ⟨y / (4 * T), y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, by positivity, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, i, e, -, -, small, true_, st, true', st'⟩ := states l l0 e1
  have g0 := mul_nonneg l0.le (Real.sqrt_nonneg (∑ k, (ρ k * ‖d‖) ^ 2))
  have moves := change l l0 e2 (e3.trans (min_le_left _ _)) E Φ true_ st
  exact ⟨e, i, fun n => floor i (Φ n), small, fun n => ⟨Φ n, rfl⟩, shown_floor cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym l0 ρ st.one.summable st'.one true' y0 moves e4, ⟨_, 0, Lightclock.light_course st'.one true' (single_le l ρ (Atomlight.beside_norm d))⟩, fun s δ δ0 follows => all_paces group hh self st.one true_ g0 (single_le l ρ le_rfl) T0 (e3.trans (min_le_right _ _)) moves δ0 (follows_floor st.one follows)⟩

#print axioms rest_small
#print axioms paces
#print axioms rest_times
#print axioms paces_mean
#print axioms changes_by
#print axioms pace_costs
#print axioms faster
#print axioms all_paces
#print axioms own_pace
#print axioms back_floor
#print axioms follows_floor
#print axioms pace_in_universe
end Ownpace
