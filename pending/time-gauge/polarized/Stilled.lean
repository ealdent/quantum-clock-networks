import Joined
import Sifted
import Mathlib.MeasureTheory.Integral.Prod

/- **A long history has a part that does not change.** Take any motion that keeps lengths, and one state that moves by it for a long time. Add up all its moments, with a weight that rises slowly from zero and falls slowly to zero, and with the phase of one tone. The result is a state for which the energy of the motion is nearly sharp: the energy times the state is a number times the state, up to a rest that is as small as one likes if the history is long. So nothing in this state changes. The tone can be chosen so that what holds at almost all moments of the history also holds for this one state. -/
namespace Stilled
open Dials Joined Sifted Filter Topology MeasureTheory Asymptotics
open scoped InnerProductSpace ComplexConjugate

/-- The weight: it rises from zero and falls to zero. -/
noncomputable def swell (x : ℝ) : ℝ := (max 0 (x * (1 - x))) ^ 2

noncomputable def slope' (x : ℝ) : ℝ := 2 * max 0 (x * (1 - x)) * (1 - 2 * x)

theorem square_moves (y : ℝ) : HasDerivAt (fun y : ℝ => (max 0 y) ^ 2) (2 * max 0 y) y := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have b : (fun h : ℝ => (max 0 (y + h)) ^ 2 - (max 0 y) ^ 2 - h • (2 * max 0 y)) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg h), smul_eq_mul, abs_le]
    rcases le_total 0 y with p | p <;> rcases le_total 0 (y + h) with q | q
    · rw [max_eq_right p, max_eq_right q]; constructor <;> nlinarith [sq_nonneg h]
    · rw [max_eq_right p, max_eq_left q]; constructor <;> nlinarith [sq_nonneg h, sq_nonneg (y + h)]
    · rw [max_eq_left p, max_eq_right q]; constructor <;> nlinarith [sq_nonneg h]
    · rw [max_eq_left p, max_eq_left q]; constructor <;> nlinarith [sq_nonneg h]
  exact b.trans_isLittleO (isLittleO_pow_id one_lt_two)

theorem swell_moves (x : ℝ) : HasDerivAt swell (slope' x) x := by
  have p : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * x) x := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).congr_deriv (by simp only [id]; ring)
  exact (square_moves _).comp x p

theorem swell_flows : Continuous swell := by unfold swell; fun_prop

theorem slope_flows : Continuous slope' := by unfold slope'; fun_prop

theorem swell_out {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : swell x = 0 ∧ slope' x = 0 := by
  have e : max 0 (x * (1 - x)) = 0 := max_eq_left (by rcases h with h | h <;> nlinarith)
  rw [swell, slope', e]
  constructor <;> ring

theorem swell_le (x : ℝ) : swell x ^ 2 ≤ 1 := by
  have a : max 0 (x * (1 - x)) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg (x - 1 / 2)])
  have b : 0 ≤ max 0 (x * (1 - x)) := le_max_left _ _
  have c : swell x ≤ 1 := pow_le_one₀ b a
  exact pow_le_one₀ (sq_nonneg _) c

theorem swell_sum : 0 < ∫ x in (0 : ℝ)..1, swell x ^ 2 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((swell_flows.pow 2).intervalIntegrable _ _) (fun x hx => ?_) one_pos
  have p : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  rw [swell, max_eq_right p.le]
  positivity

/-- The same weight for a history of the length `T`. -/
noncomputable def wave (T t : ℝ) : ℝ := swell (t / T)

noncomputable def wave' (T t : ℝ) : ℝ := slope' (t / T) / T

theorem wave_moves (T t : ℝ) : HasDerivAt (wave T) (wave' T t) t := by
  have h := (swell_moves (t / T)).comp t ((hasDerivAt_id t).div_const T)
  exact h.congr_deriv (by rw [wave', one_div]; exact (div_eq_mul_inv _ _).symm)

theorem wave_flows (T : ℝ) : Continuous (wave T) := swell_flows.comp (continuous_id.div_const T)

theorem wave_flows' (T : ℝ) : Continuous (wave' T) := (slope_flows.comp (continuous_id.div_const T)).div_const T

theorem wave_out {T : ℝ} (T0 : 0 < T) {t : ℝ} (h : t ≤ 0 ∨ T ≤ t) : wave T t = 0 ∧ wave' T t = 0 := by
  have := swell_out (x := t / T) (h.imp (fun h => div_nonpos_of_nonpos_of_nonneg h T0.le) fun h => (one_le_div T0).mpr h)
  exact ⟨this.1, by rw [wave', this.2, zero_div]⟩

theorem wave_sum {T : ℝ} (T0 : 0 < T) : ∫ t in (0 : ℝ)..T, wave T t ^ 2 = T * ∫ x in (0 : ℝ)..1, swell x ^ 2 := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := T) (fun x => swell x ^ 2) T0.ne'
  rwa [zero_div, div_self T0.ne', smul_eq_mul] at h

theorem wave_sum' {T : ℝ} (T0 : 0 < T) : ∫ t in (0 : ℝ)..T, wave' T t ^ 2 = (∫ x in (0 : ℝ)..1, slope' x ^ 2) / T := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := T) (fun x => slope' x ^ 2) T0.ne'
  rw [zero_div, div_self T0.ne', smul_eq_mul] at h
  simp only [wave', div_pow, intervalIntegral.integral_div, h]
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (U : Motion V) (x : V)

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
/-- Two integrals over stretches may change places. -/
theorem swap [NormedSpace ℝ V] {F : ℝ × ℝ → V} (hF : Continuous F) (a b c d : ℝ) : ∫ r in a..b, ∫ t in c..d, F (r, t) = ∫ t in c..d, ∫ r in a..b, F (r, t) := by
  have i : Integrable (Function.uncurry fun r t => F (r, t)) ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_smul]
  rw [integral_integral_swap i, smul_comm]

/-- The history with the weight `f` and the tone `k`. -/
noncomputable def story (T : ℝ) (f : ℝ → ℝ) (k : ℝ) : V := tone T (fun t => (f t : ℂ) • U.go t x) k

/-- **The history goes on by going on with all its moments.** -/
theorem story_go {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (k s : ℝ) : turn (k * s) • U.go s (story U x T f k) = ∫ t in (0 : ℝ)..T, (f t : ℂ) • turn (k * (t + s)) • U.go (t + s) x := by
  have c : Continuous fun t => turn (k * t) • (f t : ℂ) • U.go t x := (turn_flows k).smul ((Complex.continuous_ofReal.comp hf).smul (U.flows x))
  have i := (U.go s).toContinuousLinearMap.intervalIntegral_comp_comm (c.intervalIntegrable (μ := volume) 0 T)
  have i' : U.go s (story U x T f k) = ∫ t in (0 : ℝ)..T, U.go s (turn (k * t) • (f t : ℂ) • U.go t x) := i.symm
  rw [i', ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show turn (k * s) • U.go s (turn (k * t) • (f t : ℂ) • U.go t x) = _
  rw [map_smul, map_smul, ← U.add, smul_smul, smul_smul, smul_smul, add_comm s t, mul_add, turn_add]
  congr 1
  ring

/-- The same with the time shifted into the weight, over a stretch that holds everything. -/
theorem story_shift {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (out : ∀ t, t ≤ 0 ∨ T ≤ t → f t = 0) (k : ℝ) {A s : ℝ} (hs : |s| ≤ A) : turn (k * s) • U.go s (story U x T f k) = ∫ t in (-A)..(T + A), (f (t - s) : ℂ) • turn (k * t) • U.go t x := by
  obtain ⟨s1, s2⟩ := abs_le.mp hs
  let F : ℝ → V := fun t => (f (t - s) : ℂ) • turn (k * t) • U.go t x
  have c : Continuous F := (Complex.continuous_ofReal.comp (hf.comp (continuous_id.sub continuous_const))).smul ((turn_flows k).smul (U.flows x))
  have i : ∀ a b, IntervalIntegrable F volume a b := fun a b => c.intervalIntegrable a b
  have z1 : ∫ t in (-A)..s, F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : V)) fun t ht => by
      rw [Set.uIcc_of_le s1] at ht
      simp only [F, out (t - s) (Or.inl (by linarith [ht.2])), Complex.ofReal_zero, zero_smul]]
    simp
  have z2 : ∫ t in (T + s)..(T + A), F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : V)) fun t ht => by
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp only [F, out (t - s) (Or.inr (by linarith [ht.1])), Complex.ofReal_zero, zero_smul]]
    simp
  rw [story_go U x hf]
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := T) F s
  rw [zero_add] at h
  have e : ∫ t in (0 : ℝ)..T, (f t : ℂ) • turn (k * (t + s)) • U.go (t + s) x = ∫ t in (0 : ℝ)..T, F (t + s) := intervalIntegral.integral_congr fun t _ => by simp only [F, add_sub_cancel_right]
  rw [e, h]
  show _ = ∫ t in (-A)..(T + A), F t
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (-A) s) (i s (T + A)), ← intervalIntegral.integral_add_adjacent_intervals (i s (T + s)) (i (T + s) (T + A)), z1, z2, zero_add, add_zero]

/-- **How the history changes** is the history with the slope of the weight. -/
theorem story_change {T : ℝ} (T0 : 0 < T) (k s : ℝ) : turn (k * s) • U.go s (story U x T (wave T) k) - story U x T (wave T) k = -∫ r in (0 : ℝ)..s, turn (k * r) • U.go r (story U x T (wave' T) k) := by
  let A := |s|
  let y : ℝ → V := fun t => turn (k * t) • U.go t x
  have cy : Continuous y := (turn_flows k).smul (U.flows x)
  have a := story_shift U x (wave_flows T) (fun t h => (wave_out T0 h).1) k (A := A) (s := s) le_rfl
  have b := story_shift U x (wave_flows T) (fun t h => (wave_out T0 h).1) k (A := A) (s := 0) (by simp [A])
  rw [mul_zero, show turn 0 = 1 by simpa using turn_int 0, one_smul, U.zero] at b
  have d : ∫ r in (0 : ℝ)..s, turn (k * r) • U.go r (story U x T (wave' T) k) = ∫ r in (0 : ℝ)..s, ∫ t in (-A)..(T + A), (wave' T (t - r) : ℂ) • y t := by
    refine intervalIntegral.integral_congr fun r hr => story_shift U x (wave_flows' T) (fun t h => (wave_out T0 h).2) k ?_
    rcases Set.mem_uIcc.mp hr with ⟨p, q⟩ | ⟨p, q⟩
    · rw [abs_of_nonneg p]; exact q.trans (le_abs_self s)
    · rw [abs_of_nonpos q]; exact (neg_le_neg p).trans (neg_le_abs s)
  have cw : Continuous fun p : ℝ × ℝ => (wave' T (p.2 - p.1) : ℂ) • y p.2 := (Complex.continuous_ofReal.comp ((wave_flows' T).comp (continuous_snd.sub continuous_fst))).smul (cy.comp continuous_snd)
  have sw := swap cw 0 s (-A) (T + A)
  simp only at sw
  have inside : ∀ t, ∫ r in (0 : ℝ)..s, (wave' T (t - r) : ℂ) • y t = ((wave T t - wave T (t - s) : ℝ) : ℂ) • y t := fun t => by
    have dr : ∀ r ∈ Set.uIcc 0 s, HasDerivAt (fun r => -wave T (t - r)) (wave' T (t - r)) r := fun r _ => by
      have := (wave_moves T (t - r)).comp r ((hasDerivAt_id r).const_sub t)
      exact this.neg.congr_deriv (by ring)
    have cr : Continuous fun r => wave' T (t - r) := (wave_flows' T).comp (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt dr (cr.intervalIntegrable _ _), sub_zero]
    congr 2
    ring
  rw [d, sw, a, b]
  simp only [inside, sub_zero]
  have c1 : Continuous fun t => (wave T (t - s) : ℂ) • y t := (Complex.continuous_ofReal.comp ((wave_flows T).comp (continuous_id.sub continuous_const))).smul cy
  have c2 : Continuous fun t => (wave T t : ℂ) • y t := (Complex.continuous_ofReal.comp (wave_flows T)).smul cy
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show (wave T (t - s) : ℂ) • y t - (wave T t : ℂ) • y t = -(((wave T t - wave T (t - s) : ℝ) : ℂ) • y t)
  rw [← sub_smul, ← neg_smul]
  congr 1
  push_cast
  ring

/-- **A state in which nothing changes**, up to `κ`. The energy of the motion, applied to the state, is a number times the state, up to a rest of the size `κ`. And after every time the state is the same as before up to a phase, with an error that is at most `κ` times this time. -/
def Still (κ : ℝ) (Φ : V) : Prop :=
  ∃ e : ℝ, (∃ χ : V, ‖χ‖ ≤ κ ∧ HasDerivAt (fun s => U.go s Φ) (-Complex.I • ((e : ℂ) • Φ + χ)) 0) ∧ ∀ s : ℝ, ‖U.go s Φ - Complex.exp (-Complex.I * (e * s : ℝ)) • Φ‖ ≤ κ * |s|

omit [CompleteSpace V] in
theorem Still.smul {κ : ℝ} {Φ : V} (h : Still U κ Φ) (z : ℂ) : Still U (‖z‖ * κ) (z • Φ) := by
  obtain ⟨e, ⟨χ, hχ, d⟩, all⟩ := h
  refine ⟨e, ⟨z • χ, by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hχ (norm_nonneg _), ?_⟩, fun s => ?_⟩
  · have d' := d.const_smul z
    refine (d'.congr_of_eventuallyEq (Eventually.of_forall fun s => map_smul (U.go s) z Φ)).congr_deriv ?_
    simp only [smul_add, smul_smul]
    congr 2 <;> ring
  · rw [map_smul, smul_comm _ z, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (all s) (norm_nonneg _)

theorem turn_exp (k s : ℝ) : turn (-(k * s)) = Complex.exp (-Complex.I * ((2 * Real.pi * k) * s : ℝ)) := by
  rw [turn]; congr 1; push_cast; ring

/-- The history with one tone is still, if the weight changes slowly. -/
theorem story_still {T : ℝ} (T0 : 0 < T) (k : ℝ) : Still U ‖story U x T (wave' T) k‖ (story U x T (wave T) k) := by
  set F := story U x T (wave T) k
  set G := story U x T (wave' T) k
  have back : ∀ s, U.go s F = turn (-(k * s)) • (F + -∫ r in (0 : ℝ)..s, turn (k * r) • U.go r G) := fun s => by
    rw [← story_change U x T0 k s, add_sub_cancel, smul_smul, ← turn_add, neg_add_cancel, show turn 0 = 1 by simpa using turn_int 0, one_smul]
  have c : Continuous fun r => turn (k * r) • U.go r G := (turn_flows k).smul (U.flows G)
  refine ⟨2 * Real.pi * k, ⟨-Complex.I • G, by rw [norm_smul, norm_neg, Complex.norm_I, one_mul], ?_⟩, fun s => ?_⟩
  · have o : turn 0 = 1 := by simpa using turn_int 0
    have a : HasDerivAt (fun s : ℝ => F + -∫ r in (0 : ℝ)..s, turn (k * r) • U.go r G) (-G) 0 :=
      (((intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 0) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).neg).const_add F).congr_deriv (by rw [mul_zero, o, one_smul, U.zero])
    have b : HasDerivAt (fun s : ℝ => turn (-(k * s))) (-Complex.I * (2 * Real.pi * k : ℝ)) 0 := by
      have l := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-Complex.I * (2 * Real.pi * k : ℝ))
      have h := HasDerivAt.cexp l
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv (by simp)
      show turn (-(k * s)) = _
      rw [turn_exp]
      congr 1
      simp only [Complex.ofRealCLM_apply]
      push_cast; ring
    have m := b.smul a
    refine (m.congr_of_eventuallyEq (Eventually.of_forall fun s => back s)).congr_deriv ?_
    simp only [mul_zero, neg_zero, o, one_smul, intervalIntegral.integral_same, add_zero, smul_add, smul_smul]
    rw [show -Complex.I * -Complex.I = -1 by rw [neg_mul_neg, Complex.I_mul_I], neg_one_smul]
    abel
  · rw [← turn_exp, back, ← smul_sub, norm_smul, turn_norm, one_mul, add_sub_cancel_left, norm_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (f := fun r => turn (k * r) • U.go r G) (C := ‖G‖) fun r _ => by rw [norm_smul, turn_norm, one_mul, (U.go r).norm_map]
    rwa [sub_zero] at h

/-- How long a history has to be, if there are `n` questions. It does not depend on what moves. -/
noncomputable def long (κ η β : ℝ) (n : ℕ) : ℝ := 1 + 2 * ((∫ x in (0 : ℝ)..1, slope' x ^ 2) / κ ^ 2 + n * (β / η)) / ∫ x in (0 : ℝ)..1, swell x ^ 2

/-- **In every long history there is a state in which nothing changes.** Let the `O i` be finitely many questions whose answers are small at most moments between zero and `T`: added up over all moments, the squares are at most `β`. Then a state can be made from the history in which nothing changes, up to `κ`, and in which all these answers are small as well. -/
theorem still_part {ι : Type*} [Fintype ι] {κ η β T : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (β0 : 0 < β) (hT : long κ η β (Fintype.card ι) ≤ T) (O : ι → V →L[ℂ] V) (x1 : ‖x‖ = 1) (small : ∀ i, ∫ t in (0 : ℝ)..T, ‖O i (U.go t x)‖ ^ 2 ≤ β) :
    ∃ Φ : V, ‖Φ‖ = 1 ∧ Still U κ Φ ∧ ∀ i, ‖O i Φ‖ ^ 2 ≤ η := by
  rw [long] at hT
  set J := ∫ x in (0 : ℝ)..1, swell x ^ 2
  set J' := ∫ x in (0 : ℝ)..1, slope' x ^ 2
  have J0 : 0 < J := swell_sum
  have J1 : 0 ≤ J' := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have q0 : 0 ≤ 2 * (J' / κ ^ 2 + Fintype.card ι * (β / η)) / J := by positivity
  have T1 : 1 ≤ T := by linarith
  have T0 : 0 < T := by linarith
  let g : Bool ⊕ ι → ℝ → V := Sum.elim (fun k t => ((if k then wave T t else wave' T t : ℝ) : ℂ) • U.go t x) fun i t => O i ((wave T t : ℂ) • U.go t x)
  let a : Bool ⊕ ι → ℝ := Sum.elim (fun k => if k then -1 else 1 / κ ^ 2) fun _ => 1 / η
  have c0 : Continuous fun t => (wave T t : ℂ) • U.go t x := (Complex.continuous_ofReal.comp (wave_flows T)).smul (U.flows x)
  have c1 : Continuous fun t => (wave' T t : ℂ) • U.go t x := (Complex.continuous_ofReal.comp (wave_flows' T)).smul (U.flows x)
  have size : ∀ (f : ℝ) t, ‖(f : ℂ) • U.go t x‖ ^ 2 = f ^ 2 := fun f t => by
    rw [norm_smul, (U.go t).norm_map, x1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have i0 : ∫ t in (0 : ℝ)..T, ‖(wave T t : ℂ) • U.go t x‖ ^ 2 = T * J := by simp only [size]; exact wave_sum T0
  have i1 : ∫ t in (0 : ℝ)..T, ‖(wave' T t : ℂ) • U.go t x‖ ^ 2 = J' / T := by simp only [size]; exact wave_sum' T0
  have i2 : ∀ i, ∫ t in (0 : ℝ)..T, ‖O i ((wave T t : ℂ) • U.go t x)‖ ^ 2 ≤ β := fun i => by
    refine le_trans (intervalIntegral.integral_mono_on T0.le ((((O i).continuous.comp c0).norm.pow 2).intervalIntegrable _ _) ((((O i).continuous.comp (U.flows x)).norm.pow 2).intervalIntegrable _ _) fun t _ => ?_) (small i)
    show ‖O i ((wave T t : ℂ) • U.go t x)‖ ^ 2 ≤ ‖O i (U.go t x)‖ ^ 2
    rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (swell_le _)
  have less : ∑ i, a i * ∫ t in (0 : ℝ)..T, ‖g i t‖ ^ 2 < 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    show (-1 * ∫ t in (0 : ℝ)..T, ‖(wave T t : ℂ) • U.go t x‖ ^ 2) + 1 / κ ^ 2 * (∫ t in (0 : ℝ)..T, ‖(wave' T t : ℂ) • U.go t x‖ ^ 2) + ∑ i, 1 / η * ∫ t in (0 : ℝ)..T, ‖O i ((wave T t : ℂ) • U.go t x)‖ ^ 2 < 0
    rw [i0, i1]
    have b1 : 1 / κ ^ 2 * (J' / T) ≤ J' / κ ^ 2 := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (div_le_self J1 T1) (by positivity)
    have b2 : ∑ i, 1 / η * ∫ t in (0 : ℝ)..T, ‖O i ((wave T t : ℂ) • U.go t x)‖ ^ 2 ≤ Fintype.card ι * (β / η) := by
      refine (Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (i2 i) (by positivity) : _ ≤ 1 / η * β)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div_mul_eq_div]
    have b3 : 2 * (J' / κ ^ 2 + Fintype.card ι * (β / η)) < T * J := by
      have : 2 * (J' / κ ^ 2 + Fintype.card ι * (β / η)) / J < T := by linarith
      rwa [div_lt_iff₀ J0] at this
    have b4 : 0 ≤ J' / κ ^ 2 + Fintype.card ι * (β / η) := by positivity
    linarith
  obtain ⟨k, hk⟩ := sift T0 a (g := g) (fun i => by rcases i with (_ | _) | i; exacts [c1, c0, (O i).continuous.comp c0])
    (fun i t h => by rcases i with (_ | _) | i <;> simp [g, wave_out T0 (Or.inl h)]) (fun i t h => by rcases i with (_ | _) | i <;> simp [g, wave_out T0 (Or.inr h)]) less
  set F := story U x T (wave T) k
  set G := story U x T (wave' T) k
  have t2 : ∀ i, tone T (fun t => O i ((wave T t : ℂ) • U.go t x)) k = O i F := fun i => by
    have h := (O i).intervalIntegral_comp_comm (((turn_flows k).smul c0).intervalIntegrable (μ := volume) 0 T)
    refine Eq.trans ?_ h
    exact intervalIntegral.integral_congr fun t _ => (map_smul (O i) (turn (k * t)) _).symm
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at hk
  have hk' : -1 * ‖F‖ ^ 2 + 1 / κ ^ 2 * ‖G‖ ^ 2 + ∑ i, 1 / η * ‖O i F‖ ^ 2 < 0 := by
    simp only [← t2]
    exact hk
  have p1 : 0 ≤ 1 / κ ^ 2 * ‖G‖ ^ 2 := by positivity
  have p2 : ∀ i, 1 / η * ‖O i F‖ ^ 2 ≤ ∑ i, 1 / η * ‖O i F‖ ^ 2 := fun i => Finset.single_le_sum (f := fun i => 1 / η * ‖O i F‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  have p3 : 0 ≤ ∑ i, 1 / η * ‖O i F‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have F0 : 0 < ‖F‖ := by
    rcases (norm_nonneg F).eq_or_lt with h | h
    · rw [← h] at hk'; nlinarith
    · exact h
  have G1 : ‖F‖⁻¹ * ‖G‖ ≤ κ := by
    rw [inv_mul_le_iff₀ F0]
    have : 1 / κ ^ 2 * ‖G‖ ^ 2 ≤ ‖F‖ ^ 2 := by linarith
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), ← mul_pow] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
  have s := (story_still U x T0 k).smul U ((‖F‖⁻¹ : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at s
  refine ⟨((‖F‖⁻¹ : ℝ) : ℂ) • F, by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ F0.ne'], ?_, fun i => ?_⟩
  · obtain ⟨e, ⟨χ, h1, h2⟩, h3⟩ := s
    exact ⟨e, ⟨χ, h1.trans G1, h2⟩, fun s => (h3 s).trans (mul_le_mul_of_nonneg_right G1 (abs_nonneg _))⟩
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    have : 1 / η * ‖O i F‖ ^ 2 ≤ ‖F‖ ^ 2 := by linarith [p2 i]
    rwa [one_div_mul_eq_div, div_le_iff₀ η0] at this

#print axioms square_moves
#print axioms swell_moves
#print axioms swell_flows
#print axioms slope_flows
#print axioms swell_out
#print axioms swell_le
#print axioms swell_sum
#print axioms wave_moves
#print axioms wave_flows
#print axioms wave_flows'
#print axioms wave_out
#print axioms wave_sum
#print axioms wave_sum'
#print axioms swap
#print axioms story_go
#print axioms story_shift
#print axioms story_change
#print axioms Still.smul
#print axioms turn_exp
#print axioms story_still
#print axioms still_part
end Stilled
