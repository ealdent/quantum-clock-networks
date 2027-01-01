import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- **One energy for two things that act on each other.** A quantum system moves by itself, with an energy that may have no bound. Add to its energy a bounded one. Then there is exactly one motion with the sum as its energy. It is made here as a sum with infinitely many terms, one for each number of times that the added energy acts. For the waves and the clocks this gives one law with one total energy, in the place of many small steps. The file also has an estimate: if a state is nearly a state with a sharp value of the added energy at all times, the motion adds only a phase to it. -/
namespace Joined
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate Nat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **A motion**: it keeps all lengths, it goes on by adding times, and it does not jump. -/
structure Motion (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  go : ℝ → V →ₗᵢ[ℂ] V
  zero : ∀ x, go 0 x = x
  add : ∀ s t x, go (s + t) x = go s (go t x)
  flows : ∀ x, Continuous fun t => go t x

namespace Motion
variable (W : Motion V)

theorem back (t : ℝ) (x : V) : W.go t (W.go (-t) x) = x := by rw [← W.add, add_neg_cancel, W.zero]

theorem back' (t : ℝ) (x : V) : W.go (-t) (W.go t x) = x := by rw [← W.add, neg_add_cancel, W.zero]

theorem flows_with {y : ℝ → V} (hy : Continuous y) : Continuous fun t => W.go t (y t) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have a := tendsto_iff_norm_sub_tendsto_zero.mp (hy.tendsto s)
  have b := tendsto_iff_norm_sub_tendsto_zero.mp ((W.flows (y s)).tendsto s)
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by simpa using a.add b)
  calc ‖W.go t (y t) - W.go s (y s)‖ = ‖W.go t (y t - y s) + (W.go t (y s) - W.go s (y s))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖W.go t (y t - y s)‖ + ‖W.go t (y s) - W.go s (y s)‖ := norm_add_le _ _
    _ = _ := by rw [(W.go t).norm_map]

/-- The motion that goes back. -/
def mirror : Motion V where
  go t := W.go (-t)
  zero x := by simp only [neg_zero, W.zero]
  add s t x := by simp only [neg_add, W.add]
  flows x := (W.flows x).comp continuous_neg

variable (B : V →L[ℂ] V)

/-- The added energy at the time `s`, as the motion carries it along. -/
noncomputable def seen (s : ℝ) (x : V) : V := W.go (-s) (B (W.go s x))

theorem seen_flows {y : ℝ → V} (hy : Continuous y) : Continuous fun s => W.seen B s (y s) := by
  exact W.mirror.flows_with (B.continuous.comp (W.flows_with hy))

theorem seen_le (s : ℝ) (x : V) : ‖W.seen B s x‖ ≤ ‖B‖ * ‖x‖ := by
  rw [seen, (W.go _).norm_map]
  exact (B.le_opNorm _).trans_eq (by rw [(W.go s).norm_map])

theorem seen_add (s : ℝ) (x y : V) : W.seen B s (x + y) = W.seen B s x + W.seen B s y := by simp only [seen, map_add]

theorem seen_sub (s : ℝ) (x y : V) : W.seen B s (x - y) = W.seen B s x - W.seen B s y := by simp only [seen, map_sub]

theorem seen_smul (s : ℝ) (k : ℂ) (x : V) : W.seen B s (k • x) = k • W.seen B s x := by simp only [seen, map_smul]

theorem inner_go (s : ℝ) (x y : V) : ⟪W.go (-s) x, y⟫_ℂ = ⟪x, W.go s y⟫_ℂ := by rw [← (W.go s).inner_map_map, W.back]

variable [CompleteSpace V]

theorem seen_symm (hB : IsSelfAdjoint B) (s : ℝ) (x y : V) : ⟪W.seen B s x, y⟫_ℂ = ⟪x, W.seen B s y⟫_ℂ := by
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  rw [seen, inner_go, seen]
  have a := h (W.go s x) (W.go s y)
  have b := W.inner_go (-s) x (B (W.go s y))
  rw [neg_neg] at b
  exact a.trans b

/-- The part in which the added energy has acted `n` times. -/
noncomputable def acted : ℕ → ℝ → V → V
  | 0, _, x => x
  | n + 1, t, x => ∫ s in (0 : ℝ)..t, -Complex.I • W.seen B s (acted n s x)

omit [CompleteSpace V] in
theorem acted_flows (n : ℕ) (x : V) : Continuous fun t => W.acted B n t x := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact intervalIntegral.continuous_primitive (fun a b => ((W.seen_flows B ih).const_smul _).intervalIntegrable a b) 0

theorem power_integral (β : ℝ) (n : ℕ) (t : ℝ) : ∫ s in (0 : ℝ)..t, β * ((β * s) ^ n / n !) = (β * t) ^ (n + 1) / (n + 1)! := by
  have d : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s : ℝ => (β * s) ^ (n + 1) / (n + 1)!) (β * ((β * s) ^ n / n !)) s := fun s _ => by
    have h := (((hasDerivAt_id s).const_mul β).pow (n + 1)).div_const ((n + 1)! : ℝ)
    refine h.congr_deriv ?_
    have p : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.factorial_succ]
    push_cast
    simp only [id]
    field_simp
  have c : Continuous fun s : ℝ => β * ((β * s) ^ n / n !) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]
  simp

omit [CompleteSpace V] in
theorem acted_after (n : ℕ) (x : V) {t : ℝ} (t0 : 0 ≤ t) : ‖W.acted B n t x‖ ≤ (‖B‖ * t) ^ n / n ! * ‖x‖ := by
  induction n generalizing t with
  | zero => simp [acted]
  | succ n ih =>
    have c : Continuous fun s : ℝ => ‖B‖ * ((‖B‖ * s) ^ n / n !) * ‖x‖ := by fun_prop
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun s => -Complex.I • W.seen B s (W.acted B n s x)) (g := fun s : ℝ => ‖B‖ * ((‖B‖ * s) ^ n / n !) * ‖x‖) t0 (Eventually.of_forall fun s hs => by
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact (W.seen_le B s _).trans ((mul_le_mul_of_nonneg_left (ih hs.1.le) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)) (c.intervalIntegrable _ _)
    rwa [intervalIntegral.integral_mul_const, power_integral] at h

omit [CompleteSpace V] in
theorem acted_mirror (n : ℕ) (x : V) (t : ℝ) : W.acted B n (-t) x = W.mirror.acted (-B) n t x := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    show ∫ s in (0 : ℝ)..-t, -Complex.I • W.seen B s (W.acted B n s x) = ∫ s in (0 : ℝ)..t, -Complex.I • W.mirror.seen (-B) s (W.mirror.acted (-B) n s x)
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun s => -Complex.I • W.seen B s (W.acted B n s x))
    rw [neg_zero] at h
    rw [intervalIntegral.integral_symm, ← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show -(-Complex.I • W.seen B (-s) (W.acted B n (-s) x)) = -Complex.I • W.mirror.seen (-B) s (W.mirror.acted (-B) n s x)
    rw [ih]
    simp only [seen, mirror, neg_neg, ContinuousLinearMap.neg_apply, map_neg, smul_neg]

omit [CompleteSpace V] in
theorem acted_le (n : ℕ) (x : V) (t : ℝ) : ‖W.acted B n t x‖ ≤ (‖B‖ * |t|) ^ n / n ! * ‖x‖ := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    exact W.acted_after B n x h
  · have := W.mirror.acted_after (-B) n x (neg_nonneg.mpr h)
    rwa [← acted_mirror, neg_neg, norm_neg, ← abs_of_nonpos h] at this

omit [CompleteSpace V] in
theorem acted_add (n : ℕ) (x y : V) (t : ℝ) : W.acted B n t (x + y) = W.acted B n t x + W.acted B n t y := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have i : ∀ x : V, IntervalIntegrable (fun s => -Complex.I • W.seen B s (W.acted B n s x)) volume 0 t := fun x => ((W.seen_flows B (W.acted_flows B n x)).const_smul _).intervalIntegrable _ _
    show ∫ s in (0 : ℝ)..t, _ = (∫ s in (0 : ℝ)..t, _) + ∫ s in (0 : ℝ)..t, _
    rw [← intervalIntegral.integral_add (i x) (i y)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ih, seen_add, smul_add]

omit [CompleteSpace V] in
theorem acted_smul (n : ℕ) (k : ℂ) (x : V) (t : ℝ) : W.acted B n t (k • x) = k • W.acted B n t x := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    show ∫ s in (0 : ℝ)..t, _ = k • ∫ s in (0 : ℝ)..t, _
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ih, seen_smul]
    rw [smul_comm]

theorem acted_all (x : V) (t : ℝ) : Summable fun n => W.acted B n t x :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (‖B‖ * |t|)).mul_right ‖x‖) fun n => W.acted_le B n x t

/-- What the added energy does until the time `t`, as the motion carries it along. -/
noncomputable def turned (t : ℝ) (x : V) : V := ∑' n, W.acted B n t x

theorem turned_flows (x : V) : Continuous fun t => W.turned B t x := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have on : ContinuousOn (fun t => W.turned B t x) (Set.Icc (s - 1) (s + 1)) := by
    refine continuousOn_tsum (u := fun n => (‖B‖ * (|s| + 1)) ^ n / n ! * ‖x‖) (fun n => (W.acted_flows B n x).continuousOn) ((Real.summable_pow_div_factorial _).mul_right _) fun n t ht => (W.acted_le B n x t).trans ?_
    have a : |t| ≤ |s| + 1 := by
      have : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc |t| = |s + (t - s)| := by ring_nf
        _ ≤ |s| + |t - s| := abs_add_le _ _
        _ ≤ _ := by linarith
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a (norm_nonneg _)) n) (by positivity)) (norm_nonneg _)
  exact on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The equation of motion as an integral. -/
theorem turned_integral (x : V) (t : ℝ) : W.turned B t x = x + ∫ s in (0 : ℝ)..t, -Complex.I • W.seen B s (W.turned B s x) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := t) (F := fun n s => -Complex.I • W.seen B s (W.acted B n s x)) (f := fun s => -Complex.I • W.seen B s (W.turned B s x)) (fun n _ => ‖B‖ * ((‖B‖ * |t|) ^ n / n ! * ‖x‖))
    (fun n => ((W.seen_flows B (W.acted_flows B n x)).const_smul _).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun s hs => by
      have a : |s| ≤ |t| := by
        rcases Set.mem_uIoc.mp hs with ⟨p, q⟩ | ⟨p, q⟩
        · rw [abs_of_pos p, abs_of_pos (p.trans_le q)]; exact q
        · rw [abs_of_nonpos q, abs_of_neg (p.trans_le q)]; linarith
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (W.seen_le B s _).trans (mul_le_mul_of_nonneg_left ((W.acted_le B n x s).trans ?_) (norm_nonneg _))
      gcongr)
    (Eventually.of_forall fun s _ => ((Real.summable_pow_div_factorial _).mul_right _).mul_left _)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ => by
      have a := (W.acted_all B x s).hasSum
      have b := ((-Complex.I) • ((W.go (-s)).toContinuousLinearMap ∘L B ∘L (W.go s).toContinuousLinearMap)).hasSum a
      exact b)
  rw [turned, (W.acted_all B x t).tsum_eq_zero_add]
  exact congrArg _ h.tsum_eq

theorem turned_moves (x : V) (t : ℝ) : HasDerivAt (fun t => W.turned B t x) (-Complex.I • W.seen B t (W.turned B t x)) t := by
  have c : Continuous fun s => -Complex.I • W.seen B s (W.turned B s x) := (W.seen_flows B (W.turned_flows B x)).const_smul _
  have d := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add x
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun s => W.turned_integral B x s)

theorem turned_zero (x : V) : W.turned B 0 x = x := by rw [turned_integral, intervalIntegral.integral_same, add_zero]

variable (hB : IsSelfAdjoint B)
include hB

/-- What obeys the equation keeps its length. -/
theorem obeys_norm {y : ℝ → V} (h : ∀ t, HasDerivAt y (-Complex.I • W.seen B t (y t)) t) (t : ℝ) : ‖y t‖ = ‖y 0‖ := by
  have d : ∀ t, HasDerivAt (fun t => ⟪y t, y t⟫_ℂ) 0 t := fun t => by
    refine ((h t).inner ℂ (h t)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, W.seen_symm B hB]
    simp
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have r := congrArg Complex.re c
  have e : ∀ x : V, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [e, e] at r
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp r

/-- The start fixes the motion. -/
theorem obeys_one {y y' : ℝ → V} (h : ∀ t, HasDerivAt y (-Complex.I • W.seen B t (y t)) t) (h' : ∀ t, HasDerivAt y' (-Complex.I • W.seen B t (y' t)) t) (e : y 0 = y' 0) (t : ℝ) : y t = y' t := by
  have n := W.obeys_norm B hB (y := fun t => y t - y' t) (fun t => ((h t).sub (h' t)).congr_deriv (by rw [seen_sub, smul_sub])) t
  simp only [e, sub_self, norm_zero] at n
  exact sub_eq_zero.mp (norm_eq_zero.mp n)

/-- The same as a map that keeps lengths. -/
noncomputable def turner (t : ℝ) : V →ₗᵢ[ℂ] V where
  toFun := W.turned B t
  map_add' x y := (tsum_congr fun n => W.acted_add B n x y t).trans ((W.acted_all B x t).hasSum.add (W.acted_all B y t).hasSum).tsum_eq
  map_smul' k x := (tsum_congr fun n => W.acted_smul B n k x t).trans ((W.acted_all B x t).hasSum.const_smul k).tsum_eq
  norm_map' x := (W.obeys_norm B hB (W.turned_moves B x) t).trans (congrArg _ (W.turned_zero B x))

/-- **The motion with the sum of the two energies.** -/
noncomputable def join : Motion V where
  go t := (W.go t).comp (W.turner B hB t)
  zero x := (W.zero _).trans (W.turned_zero B x)
  add s t x := by
    show W.go (s + t) (W.turned B (s + t) x) = W.go s (W.turned B s (W.go t (W.turned B t x)))
    rw [W.add]
    congr 1
    refine W.obeys_one B hB (y := fun s => W.go t (W.turned B (s + t) x)) (fun s => ?_) (W.turned_moves B _) (by simp only [zero_add, turned_zero]) s
    have d := HasFDerivAt.comp_hasDerivAt s (((W.go t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt (x := W.turned B (s + t) x)) ((W.turned_moves B x (s + t)).comp_add_const s t)
    refine d.congr_deriv ?_
    show W.go t (-Complex.I • W.go (-(s + t)) (B (W.go (s + t) (W.turned B (s + t) x)))) = -Complex.I • W.go (-s) (B (W.go s (W.go t (W.turned B (s + t) x))))
    rw [map_smul, ← W.add, ← W.add, neg_add_rev, add_neg_cancel_left]
  flows x := W.flows_with (W.turned_flows B x)

theorem join_go (t : ℝ) (x : V) : (W.join B hB).go t x = W.go t (W.turned B t x) := rfl

/-- **Its energy is the sum.** -/
theorem join_energy {x e : V} (h : HasDerivAt (fun t => W.go t x) (-Complex.I • e) 0) : HasDerivAt (fun t => (W.join B hB).go t x) (-Complex.I • (e + B x)) 0 := by
  have v := W.turned_moves B x 0
  rw [turned_zero, show W.seen B 0 x = B x by rw [seen, neg_zero, W.zero, W.zero]] at v
  have a : HasDerivAt (fun t => W.go t (W.turned B t x - x)) (-Complex.I • B x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [hasDerivAt_iff_tendsto_slope] at v
    have e : ∀ t, slope (fun t => W.go t (W.turned B t x - x)) 0 t = W.go t (slope (fun t => W.turned B t x) 0 t) := fun t => by
      simp only [slope, turned_zero, vsub_eq_sub, sub_self, map_zero, sub_zero]
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    refine (tendsto_congr e).mpr (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    have b := ((W.flows (-Complex.I • B x)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have p := tendsto_iff_norm_sub_tendsto_zero.mp v
    have q := tendsto_iff_norm_sub_tendsto_zero.mp b
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by simpa only [W.zero, add_zero] using p.add q)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (W.go t (-Complex.I • B x)) _).trans ?_
    rw [← map_sub, (W.go t).norm_map]
  refine ((h.add a).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by rw [smul_add])
  show W.go t (W.turned B t x) = W.go t x + W.go t (W.turned B t x - x)
  rw [map_sub, add_sub_cancel]

/-- **If the added energy is nearly sharp all the time, it adds only a phase.** -/
theorem join_phase {r θ : ℝ → ℝ} (hr : Continuous r) (hθ : ∀ t, HasDerivAt θ (r t) t) (θ0 : θ 0 = 0) (x : V) {T : ℝ} (T0 : 0 ≤ T) :
    ‖(W.join B hB).go T x - Complex.exp (-Complex.I * θ T) • W.go T x‖ ^ 2 ≤ 2 * ‖x‖ * ∫ s in (0 : ℝ)..T, ‖W.seen B s x - (r s : ℂ) • x‖ := by
  let z : ℝ → ℂ := fun t => Complex.exp (-Complex.I * θ t)
  have z1 : ∀ t, ‖z t‖ = 1 := fun t => by
    show ‖Complex.exp (-Complex.I * θ t)‖ = 1
    rw [show -Complex.I * (θ t : ℂ) = ((-θ t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have zd : ∀ t, HasDerivAt z (-Complex.I * r t * z t) t := fun t => by
    refine (HasDerivAt.cexp ((hθ t).ofReal_comp.const_mul (-Complex.I))).congr_deriv ?_
    exact mul_comm _ _
  let F : ℝ → ℂ := fun t => ⟪W.turned B t x, z t • x⟫_ℂ
  let F' : ℝ → ℂ := fun t => Complex.I * z t * ⟪W.turned B t x, W.seen B t x - (r t : ℂ) • x⟫_ℂ
  have d : ∀ t, HasDerivAt F (F' t) t := fun t => by
    refine ((W.turned_moves B x t).inner ℂ ((zd t).smul_const x)).congr_deriv ?_
    simp only [F', inner_smul_right, inner_smul_left, W.seen_symm B hB, inner_sub_right, map_neg, Complex.conj_I]
    ring
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (zd t).continuousAt
  have cs : Continuous fun t => W.seen B t x - (r t : ℂ) • x := (W.seen_flows B continuous_const).sub ((Complex.continuous_ofReal.comp hr).smul continuous_const)
  have c : Continuous F' := (continuous_const.mul cz).mul ((W.turned_flows B x).inner cs)
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => d t) (c.intervalIntegrable _ _)
  have n : ‖F T - F 0‖ ≤ ‖x‖ * ∫ s in (0 : ℝ)..T, ‖W.seen B s x - (r s : ℂ) • x‖ := by
    rw [← i, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le T0 (Eventually.of_forall fun s _ => ?_) ((continuous_const.mul cs.norm).intervalIntegrable _ _)
    rw [norm_mul, norm_mul, Complex.norm_I, z1, one_mul, one_mul]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [W.obeys_norm B hB (W.turned_moves B x) s, turned_zero]
  have F0 : F 0 = (‖x‖ ^ 2 : ℝ) := by
    show ⟪W.turned B 0 x, Complex.exp (-Complex.I * θ 0) • x⟫_ℂ = _
    rw [turned_zero, θ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have e : ‖(W.join B hB).go T x - Complex.exp (-Complex.I * θ T) • W.go T x‖ = ‖W.turned B T x - z T • x‖ := by
    rw [join_go, ← map_smul, ← map_sub, (W.go T).norm_map]
  have s := norm_sub_sq (𝕜 := ℂ) (W.turned B T x) (z T • x)
  rw [norm_smul, z1, one_mul, W.obeys_norm B hB (W.turned_moves B x) T, turned_zero] at s
  have re : ‖x‖ ^ 2 - ‖F T - F 0‖ ≤ (F T).re := by
    have a := (abs_le.mp (Complex.abs_re_le_norm (F T - F 0))).1
    rw [Complex.sub_re, F0, Complex.ofReal_re] at a
    rw [F0]
    linarith
  have s' : ‖W.turned B T x - z T • x‖ ^ 2 = ‖x‖ ^ 2 - 2 * (F T).re + ‖x‖ ^ 2 := s
  rw [e, s']
  linarith
end Motion

#print axioms Motion.back
#print axioms Motion.back'
#print axioms Motion.flows_with
#print axioms Motion.seen_flows
#print axioms Motion.seen_le
#print axioms Motion.seen_add
#print axioms Motion.seen_sub
#print axioms Motion.seen_smul
#print axioms Motion.inner_go
#print axioms Motion.seen_symm
#print axioms Motion.acted_flows
#print axioms Motion.power_integral
#print axioms Motion.acted_after
#print axioms Motion.acted_mirror
#print axioms Motion.acted_le
#print axioms Motion.acted_add
#print axioms Motion.acted_smul
#print axioms Motion.acted_all
#print axioms Motion.turned_flows
#print axioms Motion.turned_integral
#print axioms Motion.turned_moves
#print axioms Motion.turned_zero
#print axioms Motion.obeys_norm
#print axioms Motion.obeys_one
#print axioms Motion.join_go
#print axioms Motion.join_energy
#print axioms Motion.join_phase
end Joined
