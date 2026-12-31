import Raisedlaw
import Lawstands
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- **The law of light and matter in a box, before they act on each other.** The matter has finitely many independent states, and the room is a box: only finitely many patterns of quanta have an energy up to a given bound. Then the matter has an energy that is a bounded operator (`matter`). One over the energy of the light is a compact operator (`box_packs`). So the law is held by a compact operator in the sense of `Raisedlaw.Holds` (`free_holds`). `Enoughstates` uses this. -/
namespace Boxlaw
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Atomlight Truecounts Truelight Lawstands Raisedlaw Sharpstates MeasureTheory Filter Topology

section rate
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- The law `R` of the matter at the time `t`, as a bounded operator. -/
noncomputable def step (R : ℝ → W ≃ₗᵢ[ℂ] W) (t : ℝ) : W →L[ℂ] W := (R t).toContinuousLinearEquiv

/-- A law on finitely many independent states that is continuous in time and does the same at every time can be differentiated. -/
theorem smooth (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) : ∃ D : W →L[ℂ] W, HasDerivAt (step R) D 0 := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have c : Continuous (step R) := continuous_clm_apply.mpr cont
  have zero : step R 0 = 1 := ContinuousLinearMap.ext fun w => (R 0).injective (by show R 0 (R 0 w) = R 0 w; rw [← group, add_zero])
  have int : ∀ a b, IntervalIntegrable (step R) volume a b := fun a b => c.intervalIntegrable a b
  have grow : ∀ t, HasDerivAt (fun a => ∫ s in (0 : ℝ)..a, step R s) (step R t) t := fun t => intervalIntegral.integral_hasDerivAt_right (int 0 t) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have near := (grow 0).tendsto_slope_zero
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, zero] at near
  obtain ⟨a, ha⟩ := (near.eventually (Units.isOpen.mem_nhds isUnit_one)).exists
  obtain ⟨J, hJ, -⟩ := isUnit_iff_exists.mp ha
  have e : step R = fun t => (a⁻¹ • ((∫ s in (0 : ℝ)..t + a, step R s) - ∫ s in (0 : ℝ)..t, step R s)) * J := funext fun t => by
    have k : step R t * ∫ s in (0 : ℝ)..a, step R s = (∫ s in (0 : ℝ)..t + a, step R s) - ∫ s in (0 : ℝ)..t, step R s := by
      rw [intervalIntegral.integral_interval_sub_left (int _ _) (int _ _)]
      have h := (ContinuousLinearMap.mul ℂ (W →L[ℂ] W) (step R t)).intervalIntegral_comp_comm (int 0 a)
      have g := intervalIntegral.integral_comp_add_left (a := 0) (b := a) (step R) t
      rw [add_zero] at g
      rw [← g]
      refine h.symm.trans (intervalIntegral.integral_congr fun s _ => ?_)
      exact ContinuousLinearMap.ext fun w => (group t s w).symm
    rw [← k, ← mul_smul_comm, mul_assoc, hJ, mul_one]
  rw [e]
  exact ⟨_, ((((grow (0 + a)).comp_add_const 0 a).sub (grow 0)).const_smul a⁻¹).mul_const J⟩

/-- **The law of the matter has an energy** `h`. It is a bounded operator that is its own adjoint, because the matter has finitely many independent states. -/
theorem matter (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) : ∃ h : W →L[ℂ] W, (∀ x y, ⟪h x, y⟫_ℂ = ⟪x, h y⟫_ℂ) ∧ ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t := by
  obtain ⟨D, hD⟩ := smooth cont group
  have zero : ∀ w, R 0 w = w := fun w => (R 0).injective (by rw [← group, add_zero])
  have d : ∀ w, HasDerivAt (fun t => R t w) (D w) 0 := fun w => ((ContinuousLinearMap.apply ℂ W w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hD
  refine ⟨Complex.I • D, fun x y => ?_, fun w t => ?_⟩
  · have k := (d x).inner ℂ (d y)
    simp only [LinearIsometryEquiv.inner_map_map, zero] at k
    have z := k.unique (hasDerivAt_const _ _)
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination -Complex.I * z
  · have back : ∀ s z, (R s).symm z = R (-s) z := fun s z => (Onlywaves.back_eq _ _ _).mpr (by rw [← group, add_neg_cancel, zero])
    have e : (fun s => (R s).symm w) = fun s => (R t).symm (R (t - s) w) := funext fun s => by
      rw [back, back, ← group]
      congr 2
      ring
    have d' : HasDerivAt (fun s => R (t - s) w) (-D w) t := by
      have := (d w)
      rw [← sub_self t] at this
      simpa only [neg_smul, one_smul] using this.scomp t ((hasDerivAt_id t).const_sub t)
    rw [e]
    refine ((((R t).symm.toContinuousLinearEquiv : W →L[ℂ] W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d').congr_deriv ?_
    show (R t).symm (-D w) = Complex.I • (R t).symm (Complex.I • D w)
    rw [map_smul, smul_smul, Complex.I_mul_I, map_neg, neg_one_smul]

end rate

section box
variable {κ : Type*} {f : κ → ℝ}

/-- In a box every wave has a positive energy. Otherwise any number of quanta could be put into a wave without passing the energy zero. -/
theorem positive (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (k : κ) : 0 < f k := by
  by_contra h
  have inj : Function.Injective fun m : ℕ => Finsupp.single k m := Finsupp.single_injective k
  refine Set.infinite_range_of_injective inj ((box 0).subset ?_)
  rintro _ ⟨m, rfl⟩
  show energy f (Finsupp.single k m) ≤ 0
  rw [energy_one]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp h)

/-- In a box no pattern of quanta has an energy below zero. -/
theorem energy_pos (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (n : κ →₀ ℕ) : 0 ≤ energy f n :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (positive box k).le

end box

section field
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {m : ℝ}

/-- The weight of the pattern `n`: one over its energy, raised by `m`. -/
noncomputable def part (f : κ → ℝ) (m : ℝ) (n : κ →₀ ℕ) : ℂ := ((energy f n + m)⁻¹ : ℝ)

omit [Countable κ] in
theorem part_norm (pos : ∀ n, 0 ≤ energy f n) (m1 : 1 ≤ m) (n : κ →₀ ℕ) : ‖part f m n‖ = (energy f n + m)⁻¹ := by
  rw [part, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [pos n]))]

omit [Countable κ] in
theorem part_le (pos : ∀ n, 0 ≤ energy f n) (m1 : 1 ≤ m) (n : κ →₀ ℕ) : ‖part f m n‖ ≤ 1 := by
  rw [part_norm pos m1]
  exact inv_le_one_of_one_le₀ (by linarith [pos n])

omit [Countable κ] in
/-- If a path in the field can be differentiated at every pattern, and the derivative is continuous as a whole, then the path can be differentiated as a whole. -/
theorem grown [CompleteSpace W] {p q : ℝ → Field κ W} (hq : Continuous q) (h : ∀ n t, HasDerivAt (fun t => p t n) (q t n) t) (t : ℝ) : HasDerivAt p (q t) t := by
  let ev : (κ →₀ ℕ) → Field κ W →L[ℂ] W := fun n => LinearMap.mkContinuous { toFun := fun v => v n, map_add' := fun a b => at_add a b n, map_smul' := fun c a => at_smul c a n } 1 fun v => by
    rw [one_mul]; exact Onlywaves.entry_small v n
  have int : ∀ a b, IntervalIntegrable q volume a b := fun a b => hq.intervalIntegrable a b
  have e : p = fun t => (∫ s in (0 : ℝ)..t, q s) + p 0 := funext fun t => same fun n => by
    have i := (ev n).intervalIntegral_comp_comm (int 0 t)
    have j := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => h n s) (((ev n).continuous.comp hq).intervalIntegrable 0 t)
    rw [at_add]
    refine (eq_add_of_sub_eq (j.symm.trans i))
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (int 0 t) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).add_const _

/-- A state on finitely many patterns. -/
noncomputable def few_ (s : Finset (κ →₀ ℕ)) : (s → W) →ₗ[ℂ] Field κ W where
  toFun u := ∑ n : s, only n.1 (u n)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => same fun m => ?_
    classical
    rw [at_add, only_at, only_at, only_at]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => only_smul n.1 c (u n)

omit [Countable κ] in
theorem few_at (s : Finset (κ →₀ ℕ)) (v : Field κ W) (m : κ →₀ ℕ) [Decidable (m ∈ s)] : few_ s (fun n => v n.1) m = if m ∈ s then v m else 0 := by
  classical
  have sum_at : ∀ (t : Finset s) (g : s → Field κ W), (∑ n ∈ t, g n) m = ∑ n ∈ t, g n m := fun t g => by
    induction t using Finset.induction_on with
    | empty => exact Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure (κ →₀ ℕ))) m
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, at_add, ih]
  show (∑ n : s, only n.1 (v n.1) : Field κ W) m = _
  rw [sum_at]
  simp only [only_at]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun n _ hn => if_neg fun e => hn (Subtype.ext e.symm)) fun hn => absurd (Finset.mem_univ _) hn, if_pos rfl]
  · exact Finset.sum_eq_zero fun n _ => if_neg fun e => h (by rw [e]; exact n.2)

/-- **In a box one over the energy is a compact operator**, if the matter has finitely many independent states. -/
theorem box_packs [FiniteDimensional ℂ W] (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (m1 : 1 ≤ m) (hg : ∀ n, ‖part f m n‖ ≤ 1) : Packs (weigh (W := W) (part f m) hg) := fun r => by
  classical
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have : ProperSpace W := FiniteDimensional.proper ℂ W
  refine Metric.totallyBounded_iff.mpr fun ε ε0 => ?_
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (|r| + 1) / ε := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  set s := (box C).toFinset with hs
  have tot : TotallyBounded (few_ (W := W) s '' Metric.closedBall 0 |r|) := (isCompact_closedBall _ _).totallyBounded.image (few_ (W := W) s).toContinuousLinearMap.uniformContinuous
  obtain ⟨t, ft, ht⟩ := Metric.totallyBounded_iff.mp tot (ε / 2) (half_pos ε0)
  refine ⟨t, ft, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have vr : ‖v‖ ≤ |r| := (mem_closedBall_zero_iff.mp hv).trans (le_abs_self r)
  obtain ⟨w, hw⟩ : ∃ w, w = weigh (part f m) hg v := ⟨_, rfl⟩
  have wr : ‖w‖ ≤ |r| := by rw [hw]; exact (weigh_small v).trans vr
  have inball : few_ s (fun n => w n.1) ∈ few_ (W := W) s '' Metric.closedBall 0 |r| :=
    ⟨_, mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (abs_nonneg r)).mpr fun n => (Onlywaves.entry_small w n.1).trans wr), rfl⟩
  obtain ⟨y, yt, hy⟩ := Set.mem_iUnion₂.mp (ht inball)
  have gap : ‖w - few_ s (fun n => w n.1)‖ ≤ C⁻¹ * ‖v‖ := norm_le_at fun n => by
    have sub_at : (w - few_ s (fun n => w n.1)) n = w n - few_ s (fun n => w n.1) n := Measure.ae_count_iff.mp (Lp.coeFn_sub _ _) n
    rw [sub_at, few_at]
    split_ifs with h
    · rw [sub_self, norm_zero]; positivity
    · have big : C < energy f n := by
        rw [hs, Set.Finite.mem_toFinset] at h
        exact not_le.mp h
      rw [sub_zero, hw, weigh_at, norm_smul, part_norm (energy_pos box) m1]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ C0 (by linarith)) (norm_nonneg _)
  have small : C⁻¹ * ‖v‖ < ε / 2 := by
    rw [hC, inv_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  refine Set.mem_iUnion₂.mpr ⟨y, yt, ?_⟩
  rw [Metric.mem_ball] at hy ⊢
  rw [← hw]
  calc dist w y ≤ dist w (few_ s fun n => w n.1) + dist (few_ s fun n => w n.1) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_lt (by rw [dist_eq_norm]; exact gap.trans_lt small) hy
    _ = ε := add_halves ε

/-- A real weight is its own adjoint. -/
theorem weigh_real [CompleteSpace W] {θ : (κ →₀ ℕ) → ℝ} (hg : ∀ n, ‖(θ n : ℂ)‖ ≤ 1) (x y : Field κ W) : ⟪weigh (fun n => (θ n : ℂ)) hg x, y⟫_ℂ = ⟪x, weigh (fun n => (θ n : ℂ)) hg y⟫_ℂ := by
  have e : adjoint (weigh (W := W) (fun n => (θ n : ℂ)) hg) = weigh (fun n => (θ n : ℂ)) hg := by
    rw [weigh_star]
    exact ContinuousLinearMap.ext fun x => same fun n => by rw [weigh_at, weigh_at, Complex.conj_ofReal]
  rw [← adjoint_inner_right, e]

/-- A weight that is nowhere below zero has no mean below zero. -/
theorem weigh_pos [CompleteSpace W] {θ : (κ →₀ ℕ) → ℝ} (h0 : ∀ n, 0 ≤ θ n) (hg : ∀ n, ‖(θ n : ℂ)‖ ≤ 1) (x : Field κ W) : 0 ≤ (⟪weigh (fun n => (θ n : ℂ)) hg x, x⟫_ℂ).re := by
  have r1 : ∀ n, ‖((√(θ n) : ℝ) : ℂ)‖ ≤ 1 := fun n => by
    have := hg n
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 n)] at this
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr this
  have e : weigh (fun n => (θ n : ℂ)) hg x = weigh (fun n => ((√(θ n) : ℝ) : ℂ)) r1 (weigh (fun n => ((√(θ n) : ℝ) : ℂ)) r1 x) := same fun n => by
    rw [weigh_at, weigh_at, weigh_at, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (h0 n)]
  rw [e, weigh_real]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- The path of a state with one over the energy in front can be differentiated. This is the law without the interaction, with the energy `h` of the matter. -/
theorem free_moves [CompleteSpace W] {h : W →L[ℂ] W} (cont : ∀ w, Continuous fun t => R t w) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (pos : ∀ n, 0 ≤ energy f n) (m1 : 1 ≤ m) (hg : ∀ n, ‖part f m n‖ ≤ 1) (w : Field κ W) (t : ℝ) :
    HasDerivAt (fun t => (law f R t).symm (weigh (part f m) hg w)) (Complex.I • (law f R t).symm (w - (m : ℂ) • weigh (part f m) hg w + beside h (weigh (part f m) hg w))) t := by
  refine grown (q := fun t => Complex.I • (law f R t).symm (w - (m : ℂ) • weigh (part f m) hg w + beside h (weigh (part f m) hg w))) ((back_cont (field_cont cont) _).const_smul _) (fun n t => ?_) t
  obtain ⟨x, hx⟩ : ∃ x, x = weigh (part f m) hg w n := ⟨_, rfl⟩
  have back : w n = ((energy f n + m : ℝ) : ℂ) • x := by
    have : ((energy f n + m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [pos n] : energy f n + m ≠ 0)
    rw [hx, weigh_at, part, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ this, one_smul]
  have sub_at : ∀ a b : Field κ W, (a - b) n = a n - b n := fun a b => Measure.ae_count_iff.mp (Lp.coeFn_sub a b) n
  have turned : ∀ t, conj (turn (-energy f n * t)) = turn (energy f n * t) := fun t => by rw [Anyroom.turn_conj]; congr 1; ring
  have e : (fun t => (law f R t).symm (weigh (part f m) hg w) n) = fun t => turn (energy f n * t) • (R t).symm x := funext fun t => by rw [law_back, ← hx, turned]
  rw [e, at_smul, law_back, at_add, sub_at, at_smul, beside_at, ← hx, turned, back]
  refine ((Anyroom.turn_moves (energy f n) t).smul (hh x t)).congr_deriv ?_
  have k : ((energy f n + m : ℝ) : ℂ) • x - (m : ℂ) • x + h x = (energy f n : ℂ) • x + h x := by push_cast; module
  rw [k, map_add, map_smul]
  module

/-- **The law of the waves with the matter beside them is held by a compact operator**, if the room is a box and the matter has finitely many independent states. -/
theorem free_holds [FiniteDimensional ℂ W] {h : W →L[ℂ] W} (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (symh : ∀ x y, ⟪h x, y⟫_ℂ = ⟪x, h y⟫_ℂ) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (m1 : 1 ≤ m) (hg : ∀ n, ‖part f m n‖ ≤ 1) :
    Holds (law f R) (weigh (part f m) hg) (beside h) m := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have pos := energy_pos box
  refine ⟨weigh_real hg, weigh_pos (fun n => inv_nonneg.mpr (by linarith [pos n])) hg, fun x hx => same fun n => ?_, box_packs box m1 hg, fun x y => ?_, fun x => ?_, fun t x => weigh_law t x, fun x => same fun n => ?_, free_moves cont hh pos m1 hg⟩
  · have z : (0 : Field κ W) n = 0 := Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure (κ →₀ ℕ))) n
    have e : weigh (part f m) hg x n = 0 := by rw [hx, z]
    rw [weigh_at] at e
    rw [z]
    refine (smul_eq_zero.mp e).resolve_left (norm_ne_zero_iff.mp ?_)
    rw [part_norm pos m1]
    exact (inv_pos.mpr (by linarith [pos n])).ne'
  · have e : adjoint h = h := ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by rw [adjoint_inner_left, symh]
    rw [← adjoint_inner_right, beside_star, e]
  · exact DFunLike.congr_fun (weigh_beside (g := part f m) (hg := hg) h) x
  · have zero : R 0 (x n) = x n := (R 0).injective (by rw [← group, add_zero])
    rw [law_at, zero, mul_zero, turn]
    simp

/-- The law without the interaction is held closely enough for any bounded interaction `H`. -/
theorem ready [FiniteDimensional ℂ W] (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (H : Field κ W →L[ℂ] Field κ W) :
    ∃ (A B : Field κ W →L[ℂ] Field κ W) (m : ℝ), Holds (law f R) A B m ∧ ‖H + B‖ * ‖A‖ < 1 := by
  obtain ⟨h, symh, hh⟩ := matter cont group
  have m1 : 1 ≤ ‖H + beside h‖ + 1 := by linarith [norm_nonneg (H + beside h)]
  have pos := energy_pos box
  refine ⟨weigh (part f _) (part_le pos m1), beside h, _, free_holds cont group symh hh box m1 _, ?_⟩
  have a : ‖weigh (W := W) (part f (‖H + beside h‖ + 1)) (part_le pos m1)‖ ≤ (‖H + beside h‖ + 1)⁻¹ := opNorm_le_bound _ (by positivity) fun v => norm_le_at (v := v) fun n => by
    rw [weigh_at, norm_smul, part_norm pos m1]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith [pos n])) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left a (norm_nonneg (H + beside h))).trans_lt ?_
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith

omit [Countable κ] in
/-- The states of a field with at least one wave do not have finite dimension. -/
theorem vast [Nonempty κ] [Nontrivial W] [CompleteSpace W] : ¬ FiniteDimensional ℂ (Field κ W) := fun fin => by
  classical
  obtain ⟨w, w0⟩ := exists_ne (0 : W)
  obtain ⟨k⟩ := ‹Nonempty κ›
  have ind : LinearIndependent ℂ fun j : ℕ => (only (Finsupp.single k j) w : Field κ W) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun j z => w0 ?_) fun i j ij => ?_
    · have e := only_at (Finsupp.single k j) w (Finsupp.single k j)
      rw [z, if_pos rfl] at e
      exact e.symm.trans (Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure (κ →₀ ℕ))) _)
    · show ⟪only (Finsupp.single k i) w, only (Finsupp.single k j) w⟫_ℂ = 0
      rw [only_inner, only_at, if_neg fun e => ij (Finsupp.single_injective k e), inner_zero_right]
  exact not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ)) ind.finite

end field

#print axioms smooth
#print axioms matter
#print axioms positive
#print axioms energy_pos
#print axioms part_norm
#print axioms part_le
#print axioms grown
#print axioms few_at
#print axioms box_packs
#print axioms weigh_real
#print axioms weigh_pos
#print axioms free_moves
#print axioms free_holds
#print axioms ready
#print axioms vast
end Boxlaw
