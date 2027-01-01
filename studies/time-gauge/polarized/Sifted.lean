import Dials
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space

/- **Picking one tone from a history.** Take a quantity that goes on for a while and then is over, with values in a space with lengths and angles. It is a sum of tones. The squares of the lengths of the tones add up to the total. This is Parseval's identity. The file proves it for such quantities, as a limit of finite sums. It follows that a comparison of sizes that holds for the whole holds for one tone at least. -/
namespace Sifted
open Dials Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem turn_flows (k : ℝ) : Continuous fun t : ℝ => turn (k * t) := by unfold turn; fun_prop

/-- The part of `g` with the tone `k`. -/
noncomputable def tone (T : ℝ) (g : ℝ → V) (k : ℝ) : V := ∫ t in (0 : ℝ)..T, turn (k * t) • g t

/-- The weight with which `n` tones see a distance in time. -/
noncomputable def lens (n : ℕ) (T u : ℝ) : ℝ := n * ‖hand n (u / (2 * T))‖ ^ 2 / (2 * T)

theorem lens_flows (n : ℕ) (T : ℝ) : Continuous (lens n T) := by unfold lens hand turn; fun_prop

theorem lens_nonneg {T : ℝ} (T0 : 0 < T) (n : ℕ) (u : ℝ) : 0 ≤ lens n T u := by unfold lens; positivity

theorem lens_sum {n : ℕ} (n0 : 0 < n) (T u : ℝ) : ((lens n T u : ℝ) : ℂ) = ∑ p : Fin n × Fin n, ((1 / (2 * T * n) : ℝ) : ℂ) * turn (((p.1 : ℝ) - p.2) / (2 * T) * u) := by
  have n1 : (n : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have c : ((‖hand n (u / (2 * T))‖ ^ 2 : ℝ) : ℂ) = hand n (u / (2 * T)) * conj (hand n (u / (2 * T))) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have c' : conj (hand n (u / (2 * T))) = (n : ℂ)⁻¹ * ∑ k : Fin n, turn (-(k * (u / (2 * T)))) := by simp only [hand, map_mul, map_sum, map_inv₀, Complex.conj_natCast, turn_conj]
  have e : ((lens n T u : ℝ) : ℂ) = (n : ℂ) * ((‖hand n (u / (2 * T))‖ ^ 2 : ℝ) : ℂ) / (2 * T) := by rw [lens]; push_cast; ring
  rw [e, c, c', hand, mul_mul_mul_comm, Finset.sum_mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  have s : ∑ k : Fin n, ∑ k' : Fin n, turn (k * (u / (2 * T))) * turn (-(k' * (u / (2 * T)))) = ∑ x : Fin n, ∑ y : Fin n, turn (((x : ℝ) - y) / (2 * T) * u) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by rw [← turn_add]; congr 1; ring
  rw [s]
  generalize ∑ x : Fin n, ∑ y : Fin n, turn (((x : ℝ) - y) / (2 * T) * u) = z
  push_cast
  field_simp

/-- A whole number of turns adds up to nothing. -/
theorem turn_whole {T : ℝ} (T0 : 0 < T) (k : ℤ) (a : ℝ) : ∫ t in (a - T)..(a + T), turn (k / (2 * T) * t) = if k = 0 then ((2 * T : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, zero_div, zero_mul]
    rw [show turn 0 = 1 by simpa using turn_int 0, intervalIntegral.integral_const]
    rw [show a + T - (a - T) = 2 * T by ring, ← Complex.coe_smul, smul_eq_mul, mul_one]
  · have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast h
    let w : ℂ := 2 * Real.pi * (k / (2 * T) : ℝ) * Complex.I
    have w0 : w ≠ 0 := by
      have p : ((k / (2 * T) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero k0 (by positivity)
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)) p) Complex.I_ne_zero
    have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => turn (k / (2 * T) * t) / w) (turn (k / (2 * T) * t)) t := fun t => by
      have a := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
      have b := (HasDerivAt.cexp a).div_const w
      have e : ∀ t : ℝ, Complex.exp (w * Complex.ofRealCLM t) = turn (k / (2 * T) * t) := fun t => by
        rw [turn]; congr 1; simp only [w, Complex.ofRealCLM_apply]; push_cast; ring
      refine (b.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [← e]
      · rw [e]
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) ((turn_flows _).intervalIntegrable _ _)]
    have same : turn (k / (2 * T) * (a + T)) = turn (k / (2 * T) * (a - T)) := by
      rw [show k / (2 * T) * (a + T) = k / (2 * T) * (a - T) + k by field_simp; ring, turn_add, turn_int, mul_one]
    rw [same, sub_self]

/-- All weights together are one. -/
theorem lens_total {T : ℝ} (T0 : 0 < T) {n : ℕ} (n0 : 0 < n) (a : ℝ) : ∫ u in (a - T)..(a + T), lens n T u = 1 := by
  have n1 : (n : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have T1 : (T : ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [lens_sum n0]
  rw [intervalIntegral.integral_finset_sum fun p _ => (continuous_const.mul (turn_flows _)).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul]
  have one : ∀ p : Fin n × Fin n, ∫ t in (a - T)..(a + T), turn (((p.1 : ℝ) - p.2) / (2 * T) * t) = if p.1 = p.2 then ((2 * T : ℝ) : ℂ) else 0 := fun p => by
    have := turn_whole T0 ((p.1 : ℤ) - p.2) a
    push_cast at this
    rw [this]
    refine if_congr ?_ (by push_cast; rfl) rfl
    rw [sub_eq_zero, Fin.ext_iff]
    exact_mod_cast Iff.rfl
  simp only [one]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem lens_small {T : ℝ} (T0 : 0 < T) {n : ℕ} (n0 : 0 < n) {r u : ℝ} (r0 : 0 < r) (h1 : r ≤ |u|) (h2 : |u| ≤ T) : lens n T u ≤ T / (2 * r ^ 2 * n) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have rT : r ≤ T := h1.trans h2
  have s := hand_small n0 (r := r / (2 * T)) (x := u / (2 * T)) (by positivity) (by rw [abs_div, abs_of_pos (by positivity : 0 < 2 * T)]; gcongr) (by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * T), ← sub_nonneg]
    have : 1 - r / (2 * T) - |u| / (2 * T) = (2 * T - r - |u|) / (2 * T) := by field_simp
    rw [this]
    exact div_nonneg (by linarith) (by positivity))
  have q : ‖hand n (u / (2 * T))‖ ^ 2 ≤ (1 / (2 * (r / (2 * T)) * n)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) s 2
  calc lens n T u ≤ n * (1 / (2 * (r / (2 * T)) * n)) ^ 2 / (2 * T) := by unfold lens; gcongr
    _ = _ := by field_simp

/-- The tones that `n` waves can tell apart. -/
noncomputable def pitch {n : ℕ} (T : ℝ) (p : Fin n × Fin n) : ℝ := ((p.2 : ℝ) - p.1) / (2 * T)

/-- What `n` tones make out of `g`. -/
noncomputable def blurred (n : ℕ) (T : ℝ) (g : ℝ → V) (t : ℝ) : V := ∫ s in (0 : ℝ)..T, ((lens n T (t - s) : ℝ) : ℂ) • g s

variable {g : ℝ → V} (hg : Continuous g) {T : ℝ} (T0 : 0 < T)
include hg

omit [CompleteSpace V] in
theorem blurred_sum {n : ℕ} (n0 : 0 < n) (t : ℝ) : blurred n T g t = ∑ p : Fin n × Fin n, (((1 / (2 * T * n) : ℝ) : ℂ) * turn (-(pitch T p) * t)) • tone T g (pitch T p) := by
  simp only [blurred, tone, ← intervalIntegral.integral_smul]
  rw [← intervalIntegral.integral_finset_sum fun p _ => (((turn_flows _).smul hg).const_smul _).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [lens_sum n0, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : turn (((p.1 : ℝ) - p.2) / (2 * T) * (t - s)) = turn (-pitch T p * t) * turn (pitch T p * s) := by
    rw [← turn_add]
    congr 1
    simp only [pitch]
    ring
  rw [e]
  exact congrArg (· • g s) (mul_assoc _ _ _).symm

/-- The sum of the squares of the tones. -/
theorem blurred_inner {n : ℕ} (n0 : 0 < n) : ∫ t in (0 : ℝ)..T, ⟪blurred n T g t, g t⟫_ℂ = ((1 / (2 * T * n) * ∑ p : Fin n × Fin n, ‖tone T g (pitch T p)‖ ^ 2 : ℝ) : ℂ) := by
  have e : ∀ t, ⟪blurred n T g t, g t⟫_ℂ = ∑ p : Fin n × Fin n, ((1 / (2 * T * n) : ℝ) : ℂ) * ⟪tone T g (pitch T p), turn (pitch T p * t) • g t⟫_ℂ := fun t => by
    rw [blurred_sum hg n0, sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, turn_conj, neg_mul, neg_neg, mul_assoc]
  have c : ∀ p : Fin n × Fin n, Continuous fun t => turn (pitch T p * t) • g t := fun p => (turn_flows _).smul hg
  simp only [e]
  rw [intervalIntegral.integral_finset_sum fun p _ => (continuous_const.mul (continuous_const.inner (c p))).intervalIntegrable _ _]
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have i := (innerSL ℂ (tone T g (pitch T p))).intervalIntegral_comp_comm ((c p).intervalIntegrable (μ := volume) 0 T)
  have i' : ∫ t in (0 : ℝ)..T, ⟪tone T g (pitch T p), turn (pitch T p * t) • g t⟫_ℂ = ⟪tone T g (pitch T p), tone T g (pitch T p)⟫_ℂ := i
  rw [i', inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

variable (before : ∀ t, t ≤ 0 → g t = 0) (after : ∀ t, T ≤ t → g t = 0)
include T0 before after

omit [CompleteSpace V] T0 in
theorem blurred_wide (n : ℕ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ T) : blurred n T g t = ∫ s in (t - T)..(t + T), ((lens n T (t - s) : ℝ) : ℂ) • g s := by
  have c : Continuous fun s => ((lens n T (t - s) : ℝ) : ℂ) • g s := (Complex.continuous_ofReal.comp ((lens_flows n T).comp (continuous_const.sub continuous_id))).smul hg
  have i : ∀ a b, IntervalIntegrable (fun s => ((lens n T (t - s) : ℝ) : ℂ) • g s) volume a b := fun a b => c.intervalIntegrable a b
  have z1 : ∫ s in (t - T)..0, ((lens n T (t - s) : ℝ) : ℂ) • g s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : V)) fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      simp only [before s hs.2, smul_zero]]
    simp
  have z2 : ∫ s in T..(t + T), ((lens n T (t - s) : ℝ) : ℂ) • g s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : V)) fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      simp only [after s hs.1, smul_zero]]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (t - T) 0) (i 0 (t + T)), ← intervalIntegral.integral_add_adjacent_intervals (i 0 T) (i T (t + T)), z1, z2, zero_add, add_zero, blurred]

omit [InnerProductSpace ℂ V] [CompleteSpace V] T0 in
theorem bounded : ∃ C, 0 ≤ C ∧ ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  rcases le_total t 0 with h | h
  · rw [before t h, norm_zero]; exact le_max_right _ _
  rcases le_total T t with h' | h'
  · rw [after t h', norm_zero]; exact le_max_right _ _
  · exact (hC t ⟨h, h'⟩).trans (le_max_left _ _)

/-- Many tones give `g` back. -/
theorem blurred_near {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T, ‖blurred n T g t - g t‖ ≤ ε := by
  obtain ⟨C, C0, hC⟩ := bounded hg before after
  have uc := (isCompact_Icc (a := -T) (b := 2 * T)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨r, r0, hr⟩ := Metric.uniformContinuousOn_iff_le.mp uc (ε / 2) (by positivity)
  have lim : Tendsto (fun n : ℕ => (2 * C * (T / (2 * r ^ 2)) * (2 * T)) * (n : ℝ)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * C * (T / (2 * r ^ 2)) * (2 * T))
  filter_upwards [lim.eventually_le_const (by positivity : 0 < ε / 2), eventually_gt_atTop 0] with n small n0 t ht
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have cl : Continuous fun s => lens n T (t - s) := (lens_flows n T).comp (continuous_const.sub continuous_id)
  have cl' : Continuous fun s => ((lens n T (t - s) : ℝ) : ℂ) := Complex.continuous_ofReal.comp cl
  have one : ∫ s in (t - T)..(t + T), lens n T (t - s) = 1 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => lens n T u) t]
    have := lens_total T0 n0 0
    rwa [show t - (t + T) = 0 - T by ring, show t - (t - T) = 0 + T by ring]
  have gt : g t = ∫ s in (t - T)..(t + T), ((lens n T (t - s) : ℝ) : ℂ) • g t := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal, one, Complex.ofReal_one, one_smul]
  rw [blurred_wide hg before after n ht.1 ht.2]
  rw [show ‖(∫ s in (t - T)..(t + T), ((lens n T (t - s) : ℝ) : ℂ) • g s) - g t‖ = ‖(∫ s in (t - T)..(t + T), ((lens n T (t - s) : ℝ) : ℂ) • g s) - ∫ s in (t - T)..(t + T), ((lens n T (t - s) : ℝ) : ℂ) • g t‖ from congrArg (fun x => ‖_ - x‖) gt]
  rw [← intervalIntegral.integral_sub ((cl'.smul hg).intervalIntegrable _ _) ((cl'.smul continuous_const).intervalIntegrable _ _)]
  let β : ℝ → ℝ := fun s => ε / 2 * lens n T (t - s) + 2 * C * (T / (2 * r ^ 2 * n))
  have cβ : Continuous β := (continuous_const.mul cl).add continuous_const
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := β) (by linarith) (Eventually.of_forall fun s hs => ?_) (cβ.intervalIntegrable _ _)).trans ?_
  · rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (lens_nonneg T0 n _)]
    have l0 := lens_nonneg T0 n (t - s)
    rcases le_total |t - s| r with h | h
    · have := hr s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by rw [Real.dist_eq, abs_sub_comm]; exact h)
      rw [dist_eq_norm] at this
      calc _ ≤ lens n T (t - s) * (ε / 2) := mul_le_mul_of_nonneg_left this l0
        _ ≤ _ := by rw [mul_comm]; exact le_add_of_nonneg_right (by positivity)
    · have := lens_small T0 n0 r0 h (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      calc _ ≤ T / (2 * r ^ 2 * n) * (2 * C) := mul_le_mul this ((norm_sub_le _ _).trans (by linarith [hC s, hC t])) (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_comm]; exact le_add_of_nonneg_left (by positivity)
  · rw [intervalIntegral.integral_add ((continuous_const.mul cl).intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const_mul, one, intervalIntegral.integral_const, smul_eq_mul]
    have e : (t + T - (t - T)) * (2 * C * (T / (2 * r ^ 2 * n))) = (2 * C * (T / (2 * r ^ 2)) * (2 * T)) * (n : ℝ)⁻¹ := by field_simp; ring
    rw [e]
    linarith

/-- **The squares of the tones add up to the whole.** -/
theorem tones_total : Tendsto (fun n : ℕ => 1 / (2 * T * n) * ∑ p : Fin n × Fin n, ‖tone T g (pitch T p)‖ ^ 2) atTop (𝓝 (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2)) := by
  obtain ⟨C, C0, hC⟩ := bounded hg before after
  rw [Metric.tendsto_atTop']
  intro ε ε0
  have h := (blurred_near hg T0 before after (ε := ε / (2 * T * (C + 1))) (by positivity)).and (eventually_gt_atTop 0)
  obtain ⟨n0, hn⟩ := eventually_atTop.mp h
  refine ⟨n0, fun n hn' => ?_⟩
  obtain ⟨near, np⟩ := hn n hn'.le
  have cb : Continuous (blurred n T g) := by
    rw [show blurred n T g = _ from funext fun t => blurred_sum hg np t]
    exact continuous_finset_sum _ fun p _ => (continuous_const.mul (turn_flows _)).smul continuous_const
  have a := blurred_inner hg (T := T) np
  have b : ∫ t in (0 : ℝ)..T, ⟪g t, g t⟫_ℂ = ((∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [dist_eq_norm, ← Complex.norm_real, Complex.ofReal_sub, ← a, ← b, ← intervalIntegral.integral_sub ((cb.inner hg).intervalIntegrable _ _) ((hg.inner hg).intervalIntegrable _ _)]
  have bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := fun t => ⟪blurred n T g t, g t⟫_ℂ - ⟪g t, g t⟫_ℂ) (C := ε / (2 * T * (C + 1)) * C) fun t ht => by
    rw [Set.uIoc_of_le T0.le] at ht
    show ‖⟪blurred n T g t, g t⟫_ℂ - ⟪g t, g t⟫_ℂ‖ ≤ _
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (near t ⟨ht.1.le, ht.2⟩) (hC t) (norm_nonneg _) (by positivity))
  refine bd.trans_lt ?_
  rw [sub_zero, abs_of_pos T0]
  have e : ε / (2 * T * (C + 1)) * C * T = ε * (C / (2 * (C + 1))) := by field_simp
  rw [e]
  exact mul_lt_of_lt_one_right ε0 (by rw [div_lt_one (by positivity)]; linarith)
omit hg T0 before after

/-- **One tone at least is as good as the whole.** If a comparison of sizes holds for the whole, it holds for one tone. -/
theorem sift {ι : Type*} [Fintype ι] {T : ℝ} (T0 : 0 < T) (a : ι → ℝ) {g : ι → ℝ → V} (hg : ∀ i, Continuous (g i)) (before : ∀ i t, t ≤ 0 → g i t = 0) (after : ∀ i t, T ≤ t → g i t = 0) (less : ∑ i, a i * ∫ t in (0 : ℝ)..T, ‖g i t‖ ^ 2 < 0) :
    ∃ k, ∑ i, a i * ‖tone T (g i) k‖ ^ 2 < 0 := by
  have lim := tendsto_finset_sum Finset.univ fun i _ => (tones_total (hg i) T0 (before i) (after i)).const_mul (a i)
  obtain ⟨n, hn, n0⟩ := ((lim.eventually_lt_const less).and (eventually_gt_atTop 0)).exists
  by_contra none
  push_neg at none
  refine absurd hn (not_lt.mpr ?_)
  have e : ∑ i, a i * (1 / (2 * T * n) * ∑ p : Fin n × Fin n, ‖tone T (g i) (pitch T p)‖ ^ 2) = 1 / (2 * T * n) * ∑ p : Fin n × Fin n, ∑ i, a i * ‖tone T (g i) (pitch T p)‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [e]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => none _)

#print axioms turn_flows
#print axioms lens_flows
#print axioms lens_nonneg
#print axioms lens_sum
#print axioms turn_whole
#print axioms lens_total
#print axioms lens_small
#print axioms blurred_sum
#print axioms blurred_inner
#print axioms blurred_wide
#print axioms bounded
#print axioms blurred_near
#print axioms tones_total
#print axioms sift
end Sifted
