import Manystarts
import Alltones

/- **The sum over all starts.**

`Anytime.any_time` follows a state along one history. To say something about most of a state, one has to add up what the state says at the start of many histories. The starts lie on a grid: the places have the distance `1 / √K` (`spot`), and the momenta have the distance `π / (2 R K)` (`push`). `begun` is what the state says through the packet at one start, with some distances from the middle of the packet in front.

**What is proved.** The squares of all the tones of a continuous function in a box, in any number of variables, add up to the whole of its square times `(4 δ) ^ N` (`all_tones`). So at one place, the answers for all momenta of the grid add up to the state seen through the square of the packet (`all_momenta`). At each point, the squares of the packets at all places add up to at most a fixed number (`all_places`), and the packet at a near place is not small (`near_place`). Together: the answers at any finite number of starts, squared and added up, are at most a fixed number times the whole of the state on a set that contains the balls around the places (`all_starts`). All momenta at all places near a closed and bounded set give at least a fixed part of the state on this set (`nothing_missed`). The square of the weight is at most a number times the whole of the state near the history (`weight_square`). In bounded sets of places and momenta there are at most `C √K ^ (3 N)` starts (`how_many`).

**What this does not show.** The file is only about the start. It says nothing about what happens along the histories, and it does not use the equation that the state obeys. In `nothing_missed` all momenta of the grid are needed: the file does not bound the part of the state that has large momenta. The numbers depend on the shape of the packet, on `R` and on the number of variables, which is finite. -/
namespace Manytones

section
open scoped ENNReal
open MeasureTheory Set Topology Function

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- One wave with the numbers `n`, at the equal distances `π / (2 δ)`. -/
noncomputable def ripple {ι : Type*} [Fintype ι] (δ : ℝ) (n : ι → ℤ) (x : ι → ℝ) : ℂ := Complex.exp (-(Complex.I * (Real.pi / (2 * δ) : ℝ) * ∑ i, (n i : ℂ) * x i))

theorem ripple_cont {ι : Type*} [Fintype ι] (δ : ℝ) (n : ι → ℤ) : Continuous (ripple δ n) := by unfold ripple; fun_prop

/-- The tones of one variable, with sums that may be infinite. -/
theorem line_tones {δ m : ℝ} (δ0 : 0 < δ) {f : ℝ → W} (fc : Continuous f) (zero : ∀ c, δ ≤ |c - m| → f c = 0) :
    ∑' k : ℤ, ‖∫ c, OneTime.turn (-(Real.pi * k / (2 * δ) * c)) • f c‖ₑ ^ 2 = ENNReal.ofReal (4 * δ) * ∫⁻ c, ‖f c‖ₑ ^ 2 := by
  have h := Alltones.all_tones δ0 le_rfl le_rfl fc zero
  have le : m - δ ≤ m + δ := by linarith
  have sub : ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E), (∀ c, δ ≤ |c - m| → F c = 0) → ∫ c in (m - δ)..(m + δ), F c = ∫ c, F c := fun F hF => by
    rw [intervalIntegral.integral_of_le le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc => hF c ?_
    by_contra hh
    rw [not_le, abs_lt] at hh
    exact hc ⟨by linarith, by linarith⟩
  have e : ∀ k : ℤ, ∫ c in (m - δ)..(m + δ), OneTime.turn (-(Real.pi * k / (2 * δ) * c)) • f c = ∫ c, OneTime.turn (-(Real.pi * k / (2 * δ) * c)) • f c := fun k => sub _ fun c hc => by rw [zero c hc, smul_zero]
  have e' : ∫ c in (m - δ)..(m + δ), ‖f c‖ ^ 2 = ∫ c, ‖f c‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun c hc => ?_
    rw [zero c ?_, norm_zero, zero_pow two_ne_zero]
    by_contra hh
    rw [not_le, abs_lt] at hh
    exact hc ⟨by linarith, by linarith⟩
  simp only [e, e'] at h
  have i : Integrable fun c => ‖f c‖ ^ 2 := (by fun_prop : Continuous fun c => ‖f c‖ ^ 2).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := m - δ) (b := m + δ)) fun c hc => by
    rw [zero c ?_, norm_zero, zero_pow two_ne_zero]
    by_contra hh
    rw [not_le, abs_lt] at hh
    exact hc ⟨by linarith, by linarith⟩)
  have q : ∀ w : W, ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := fun w => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  simp only [q]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable, h.tsum_eq, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal i (Filter.Eventually.of_forall fun _ => by positivity)]

/-- The tones of `n` variables in a row, with sums that may be infinite. -/
theorem row_tones {δ : ℝ} (δ0 : 0 < δ) : ∀ (d : ℕ) (a : Fin d → ℝ) (f : (Fin d → ℝ) → W), Continuous f → (∀ x, (∃ i, δ ≤ |x i - a i|) → f x = 0) →
    ∑' n : Fin d → ℤ, ‖∫ x, ripple δ n x • f x‖ₑ ^ 2 = ENNReal.ofReal (4 * δ) ^ d * ∫⁻ x, ‖f x‖ₑ ^ 2
  | 0, a, f, fc, zero => by
    have v : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default := by
      rw [volume_pi, Measure.pi_of_empty (x := default)]
    rw [tsum_eq_single default fun b hb => absurd (Subsingleton.elim b default) hb]
    simp [v, ripple]
  | d + 1, a, f, fc, zero => by
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have put : ∀ t : ℝ × (Fin d → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm t = Fin.cons t.1 t.2 := fun t => by
      simp only [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.symm_symm, Fin.insertNthEquiv_zero]
      rfl
    have pc : Continuous fun t : ℝ × (Fin d → ℝ) => (Fin.cons t.1 t.2 : Fin (d + 1) → ℝ) := Continuous.finCons (A := fun _ => ℝ) continuous_fst continuous_snd
    have gc : Continuous fun t : ℝ × (Fin d → ℝ) => f (Fin.cons t.1 t.2) := fc.comp pc
    have box : IsCompact (univ.pi fun i : Fin d => Icc (a i.succ - δ) (a i.succ + δ)) := isCompact_univ_pi fun _ => isCompact_Icc
    have z₀ : ∀ (t : ℝ) (y : Fin d → ℝ), δ ≤ |t - a 0| → f (Fin.cons t y) = 0 := fun t y h => zero _ ⟨0, by simpa using h⟩
    have z₁ : ∀ (t : ℝ) (y : Fin d → ℝ), (∃ i, δ ≤ |y i - a i.succ|) → f (Fin.cons t y) = 0 := fun t y ⟨i, h⟩ => zero _ ⟨i.succ, by simpa using h⟩
    have out : ∀ y ∉ univ.pi fun i : Fin d => Icc (a i.succ - δ) (a i.succ + δ), ∃ i, δ ≤ |y i - a i.succ| := fun y hy => by
      by_contra hh
      push_neg at hh
      exact hy fun i _ => by have := abs_lt.1 (hh i); exact ⟨by linarith, by linarith⟩
    -- the tones in the other variables
    have hc : ∀ n : Fin d → ℤ, Continuous fun t : ℝ => ∫ y, ripple δ n y • f (Fin.cons t y) := fun n => by
      rw [← continuousOn_univ]
      refine continuousOn_integral_of_compact_support box (f := fun (t : ℝ) y => ripple δ n y • f (Fin.cons t y)) ?_ fun t y _ hy => by beta_reduce; rw [z₁ t y (out y hy), smul_zero]
      exact (((ripple_cont δ n).comp continuous_snd).smul gc).continuousOn
    have split : ∀ n : Fin (d + 1) → ℤ, ∫ x, ripple δ n x • f x = ∫ t, OneTime.turn (-(Real.pi * (n 0) / (2 * δ) * t)) • ∫ y, ripple δ (Fin.tail n) y • f (Fin.cons t y) := fun n => by
      have w : ∀ t : ℝ × (Fin d → ℝ), ripple δ n (Fin.cons t.1 t.2) = OneTime.turn (-(Real.pi * (n 0) / (2 * δ) * t.1)) * ripple δ (Fin.tail n) t.2 := fun t => by
        rw [ripple, OneTime.turn, ripple, ← Complex.exp_add, Fin.sum_univ_succ]
        congr 1
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        push_cast
        ring
      have tc : Continuous fun t : ℝ × (Fin d → ℝ) => ripple δ n (Fin.cons t.1 t.2) • f (Fin.cons t.1 t.2) := ((ripple_cont δ n).comp pc).smul gc
      rw [← mp.integral_comp' (g := fun x => ripple δ n x • f x)]
      simp only [put]
      rw [Measure.volume_eq_prod, integral_prod _ (tc.integrable_of_hasCompactSupport (HasCompactSupport.intro ((isCompact_Icc (a := a 0 - δ) (b := a 0 + δ)).prod box) fun t ht => ?_))]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        beta_reduce
        rw [← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        beta_reduce
        rw [w (t, y), mul_smul]
      · by_cases h : t.2 ∈ univ.pi fun i : Fin d => Icc (a i.succ - δ) (a i.succ + δ)
        · rw [z₀ t.1 t.2 ?_, smul_zero]
          by_contra hh
          rw [not_le, abs_lt] at hh
          exact ht ⟨⟨by linarith, by linarith⟩, h⟩
        · rw [z₁ t.1 t.2 (out _ h), smul_zero]
    calc ∑' n : Fin (d + 1) → ℤ, ‖∫ x, ripple δ n x • f x‖ₑ ^ 2
        = ∑' p : (Fin d → ℤ) × ℤ, ‖∫ t, OneTime.turn (-(Real.pi * p.2 / (2 * δ) * t)) • ∫ y, ripple δ p.1 y • f (Fin.cons t y)‖ₑ ^ 2 := by
          rw [← ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ : Fin (d + 1) => ℤ)).tsum_eq]
          refine tsum_congr fun p => ?_
          rw [split]
          simp [Fin.consEquiv]
      _ = ∑' n : Fin d → ℤ, ENNReal.ofReal (4 * δ) * ∫⁻ t, ‖∫ y, ripple δ n y • f (Fin.cons t y)‖ₑ ^ 2 := by
          have k : ∀ n : Fin d → ℤ, _ := fun n => line_tones (m := a 0) δ0 (hc n) fun t ht => by simp only [z₀ t _ ht, smul_zero, integral_zero]
          rw [ENNReal.tsum_prod']
          exact tsum_congr k
      _ = ENNReal.ofReal (4 * δ) * ∫⁻ t, ∑' n : Fin d → ℤ, ‖∫ y, ripple δ n y • f (Fin.cons t y)‖ₑ ^ 2 := by
          rw [ENNReal.tsum_mul_left, lintegral_tsum fun n => ((hc n).enorm.measurable.pow_const 2).aemeasurable]
      _ = ENNReal.ofReal (4 * δ) * ∫⁻ t, ENNReal.ofReal (4 * δ) ^ d * ∫⁻ y, ‖f (Fin.cons t y)‖ₑ ^ 2 := by
          congr 1
          refine lintegral_congr fun t => row_tones δ0 d (fun i => a i.succ) (fun y => f (Fin.cons t y)) (gc.comp (Continuous.prodMk_right t)) fun y hy => z₁ t y hy
      _ = _ := by
          have gm : Measurable fun t : ℝ × (Fin d → ℝ) => ‖f (Fin.cons t.1 t.2)‖ₑ ^ 2 := gc.enorm.measurable.pow_const 2
          rw [lintegral_const_mul _ gm.lintegral_prod_right', ← mul_assoc, ← pow_succ', ← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
          simp only [put]
          rw [Measure.volume_eq_prod, lintegral_prod _ gm.aemeasurable]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- What is zero outside a closed box is zero on its rim too. -/
theorem rim_zero {ι : Type*} [Fintype ι] {δ : ℝ} (δ0 : 0 < δ) {a : ι → ℝ} {f : (ι → ℝ) → W} (fc : Continuous f) (zero : ∀ x, (∃ i, δ < |x i - a i|) → f x = 0) (x : ι → ℝ) (h : ∃ i, δ ≤ |x i - a i|) : f x = 0 := by
  obtain ⟨i, hi⟩ := h
  have c : Continuous fun t : ℝ => f (fun j => a j + t * (x j - a j)) := by fun_prop
  have l : Filter.Tendsto (fun t : ℝ => f (fun j => a j + t * (x j - a j))) (𝓝[>] 1) (𝓝 (f x)) := by
    have := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa using this
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (zero _ ⟨i, ?_⟩).symm
  have t1 : (1 : ℝ) < t := ht
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by linarith)]
  nlinarith

/-- What is continuous and zero outside a box can be integrated. -/
theorem box_integrable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {δ : ℝ} {a : ι → ℝ} {f : (ι → ℝ) → E} (fc : Continuous f) (zero : ∀ x, (∃ i, δ < |x i - a i|) → f x = 0) : Integrable f := by
  refine fc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_univ_pi fun i => isCompact_Icc (a := a i - δ) (b := a i + δ)) fun x hx => zero x ?_)
  by_contra hh
  push_neg at hh
  exact hx fun i _ => by have := abs_le.1 (hh i); exact ⟨by linarith, by linarith⟩

/-- **The squares of all the tones of a piece in a box add up to the whole.** The function may have several variables. It is continuous and zero outside the box. -/
theorem all_tones {ι : Type*} [Fintype ι] {δ : ℝ} (δ0 : 0 < δ) {a : ι → ℝ} {f : (ι → ℝ) → W} (fc : Continuous f) (zero : ∀ x, (∃ i, δ < |x i - a i|) → f x = 0) :
    HasSum (fun n : ι → ℤ => ‖∫ x, Complex.exp (-(Complex.I * (Real.pi / (2 * δ) : ℝ) * ∑ i, (n i : ℂ) * x i)) • f x‖ ^ 2) ((4 * δ) ^ Fintype.card ι * ∫ x, ‖f x‖ ^ 2) := by
  have e := Fintype.equivFin ι
  have mp := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm
  have put : ∀ y : Fin (Fintype.card ι) → ℝ, MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm y = fun i => y (e i) := fun y => by
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : ι => ℝ) y (e i)
    simpa using this
  have r := row_tones δ0 _ (fun j => a (e.symm j)) (fun y => f fun i => y (e i)) (fc.comp (by fun_prop)) fun y ⟨j, hj⟩ => rim_zero δ0 fc zero _ ⟨e.symm j, by simpa using hj⟩
  have l : ∫⁻ y : Fin (Fintype.card ι) → ℝ, ‖f fun i => y (e i)‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [put]
  have t : ∀ n : ι → ℤ, ∫ y, ripple δ (fun j => n (e.symm j)) y • f (fun i => y (e i)) = ∫ x, ripple δ n x • f x := fun n => by
    rw [← mp.integral_comp' (g := fun x => ripple δ n x • f x)]
    simp only [put]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    congr 1
    rw [ripple, ripple, ← e.sum_comp]
    simp
  have s : ∑' n : ι → ℤ, ‖∫ x, ripple δ n x • f x‖ₑ ^ 2 = ENNReal.ofReal (4 * δ) ^ Fintype.card ι * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [← l, ← r, ← (e.arrowCongr (Equiv.refl ℤ)).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← t]
    rfl
  have q : ∀ w : W, ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := fun w => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  have i : Integrable fun x => ‖f x‖ ^ 2 := box_integrable (by fun_prop) fun x hx => by rw [zero x hx, norm_zero, zero_pow two_ne_zero]
  have I0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => by positivity
  simp only [q] at s
  rw [← ofReal_integral_eq_lintegral_ofReal i (Filter.Eventually.of_forall fun _ => by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)] at s
  have sum : Summable fun n : ι → ℤ => ‖∫ x, ripple δ n x • f x‖ ^ 2 := by
    have := ENNReal.summable_toReal (s ▸ ENNReal.ofReal_ne_top)
    refine this.congr fun n => ENNReal.toReal_ofReal (by positivity)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sum, ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => by positivity) (by positivity)] at s
  rw [← s]
  exact sum.hasSum
end

section
open scoped ENNReal
open MeasureTheory Set Topology Function Movingwave Goodwave Historywave Anypart Manystarts

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The momentum with the numbers `n` on the grid: the distance of the grid is `π / (2 R K)`. -/
noncomputable def push (K R : ℝ) (k₀ : ι → ℝ) (n : ι → ℤ) : ι → ℝ := fun i => k₀ i + Real.pi / (2 * R * K) * n i
/-- The place with the numbers `m` on the grid: the distance of the grid is `1 / √K`. -/
noncomputable def spot (K : ℝ) (a₀ : ι → ℝ) (m : ι → ℤ) : ι → ℝ := fun i => a₀ i + 1 / √K * m i

/-- The size of the packet with its distances in front, squared. -/
noncomputable def share (K R : ℝ) (M₀ : ι → ι → ℂ) (l : List ι) (x : ι → ℝ) : ℝ := front K l x ^ 2 * Real.exp (-(K * hold M₀ x)) * cut R (far x) ^ 2

theorem far_cont : Continuous (far : (ι → ℝ) → ℝ) := by unfold far; fun_prop
theorem hold_cont (M₀ : ι → ι → ℂ) : Continuous (hold M₀) := by unfold hold; fun_prop

theorem share_cont (K R : ℝ) (M₀ : ι → ι → ℂ) (l : List ι) : Continuous (share K R M₀ l) := by
  have := front_cont K l
  have := hold_cont M₀
  have := (cut_cont R).comp (far_cont (ι := ι))
  unfold share
  exact (((front_cont K l).pow 2).mul (by fun_prop)).mul (this.pow 2)

theorem share_nonneg (K R : ℝ) (M₀ : ι → ι → ℂ) (l : List ι) (x : ι → ℝ) : 0 ≤ share K R M₀ l x := by unfold share; positivity

theorem share_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) (l : List ι) {x : ι → ℝ} (h : R ^ 2 ≤ far x) : share K R M₀ l x = 0 := by
  rw [share, (cut_far R0 h).1, zero_pow two_ne_zero, mul_zero]

/-- What is outside a box is outside the ball in it. -/
theorem box_far {R : ℝ} (R0 : 0 < R) {x : ι → ℝ} (h : ∃ i, R < |x i|) : R ^ 2 ≤ far x := by
  obtain ⟨i, hi⟩ := h
  have := hi.trans_le (one_le x i)
  calc R ^ 2 ≤ √(far x) ^ 2 := by gcongr
    _ = far x := Real.sq_sqrt (far_nonneg x)

/-- What the packet at the start looks with. -/
noncomputable def lens (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (l : List ι) (q : ι → ℝ) : ℂ := (front K l (q - a) : ℂ) * wave K R 1 0 k (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a)

theorem begun_lens (K R : ℝ) (M₀ : ι → ι → ℂ) (Ψ : (ι → ℝ) → W) (a k : ι → ℝ) (l : List ι) : begun K R M₀ Ψ a k l = ∫ q, lens K R M₀ a k l q • Ψ q := by
  simp only [begun, beside, mirror, map_one, lens]

theorem lens_cont (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (l : List ι) : Continuous (lens K R M₀ a k l) := by
  have h : Continuous fun q : ι → ℝ => wave K R 1 0 k (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a) :=
    (wave_cont (ι := ι) K R).comp (f := fun q : ι → ℝ => ((1 : ℂ), (0 : ℝ), k, (fun i j => (starRingEnd ℂ) (M₀ i j)), q - a)) (by fun_prop)
  exact (Complex.continuous_ofReal.comp ((front_cont K l).comp (by fun_prop))).mul h

theorem lens_size (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (l : List ι) (q : ι → ℝ) : ‖lens K R M₀ a k l q‖ ^ 2 = share K R M₀ l (q - a) := by
  rw [lens, wave, norm_mul, norm_mul, norm_mul, exp_norm, grip_hold, norm_one, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul, share, mul_assoc]
  congr 3
  push_cast
  ring_nf

/-- Another momentum of the grid adds a wave. -/
theorem lens_push {K R : ℝ} (K0 : K ≠ 0) (R0 : R ≠ 0) (M₀ : ι → ι → ℂ) (a k₀ : ι → ℝ) (l : List ι) (n : ι → ℤ) (q : ι → ℝ) :
    lens K R M₀ a (push K R k₀ n) l q = Complex.exp ((Real.pi / (2 * R) * ∑ i, n i * a i : ℝ) * Complex.I) * (ripple R n q * lens K R M₀ a k₀ l q) := by
  have e : Complex.exp (-(Complex.I * K * phase 0 (push K R k₀ n) (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a))) =
      Complex.exp ((Real.pi / (2 * R) * ∑ i, n i * a i : ℝ) * Complex.I) * (ripple R n q * Complex.exp (-(Complex.I * K * phase 0 k₀ (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a)))) := by
    rw [ripple, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have s : ∑ i, (push K R k₀ n i : ℂ) * (q - a) i = ∑ i, (k₀ i : ℂ) * (q - a) i + Real.pi / (2 * R * K) * (∑ i, (n i : ℂ) * q i - ∑ i, (n i : ℂ) * a i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [push, Pi.sub_apply]
      push_cast
      ring
    have K0' : (K : ℂ) ≠ 0 := by exact_mod_cast K0
    have R0' : (R : ℂ) ≠ 0 := by exact_mod_cast R0
    rw [phase, phase, s]
    push_cast
    field_simp
    ring
  rw [lens, lens, wave, wave, e]
  ring

/-- **All momenta at one place.** What the packets with all momenta of the grid say, squared and added up, is the whole of the state seen through the square of the packet. -/
theorem all_momenta [CompleteSpace W] {K R : ℝ} (K1 : 1 ≤ K) (R0 : 0 < R) (M₀ : ι → ι → ℂ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (a k₀ : ι → ℝ) (l : List ι) :
    HasSum (fun n : ι → ℤ => ‖begun K R M₀ Ψ a (push K R k₀ n) l‖ ^ 2)
      ((4 * R) ^ Fintype.card ι * ∫ q, front K l (q - a) ^ 2 * Real.exp (-(K * hold M₀ (q - a))) * cut R (far (q - a)) ^ 2 * ‖Ψ q‖ ^ 2) := by
  have h := all_tones R0 (a := a) (f := fun q => lens K R M₀ a k₀ l q • Ψ q) ((lens_cont K R M₀ a k₀ l).smul cΨ) fun q hq => by
    have := lens_size K R M₀ a k₀ l q
    rw [share_out R0 K M₀ l (x := q - a) (box_far R0 hq)] at this
    beta_reduce
    rw [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this), zero_smul]
  have s : ∀ q, ‖lens K R M₀ a k₀ l q • Ψ q‖ ^ 2 = front K l (q - a) ^ 2 * Real.exp (-(K * hold M₀ (q - a))) * cut R (far (q - a)) ^ 2 * ‖Ψ q‖ ^ 2 := fun q => by
    rw [norm_smul, mul_pow, lens_size, share]
  simp only [s] at h
  rw [show (fun n : ι → ℤ => ‖begun K R M₀ Ψ a (push K R k₀ n) l‖ ^ 2) = _ from funext fun n => ?_]
  · exact h
  have e : begun K R M₀ Ψ a (push K R k₀ n) l = Complex.exp ((Real.pi / (2 * R) * ∑ i, n i * a i : ℝ) * Complex.I) • ∫ q, ripple R n q • lens K R M₀ a k₀ l q • Ψ q := by
    rw [begun_lens, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [lens_push (by linarith) R0.ne', mul_smul, mul_smul]
  rw [e, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rfl
end

section
open MeasureTheory Set Topology Function Movingwave Goodwave Historywave Anypart Manystarts

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem far_times (a : ℝ) (x : ι → ℝ) : far (a • x) = a ^ 2 * far x := by
  simp only [far, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem hold_times (M : ι → ι → ℂ) (a : ℝ) (x : ι → ℝ) : hold M (a • x) = a ^ 2 * hold M x := by
  simp only [hold, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A shape that is positive is at least a number times the squared distance. -/
theorem hold_low {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) : ∃ μ, 0 < μ ∧ ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x := by
  have zero : ∀ x : ι → ℝ, far x = 0 → x = 0 := fun x h => by
    funext i
    have := one_le x i
    rw [h, Real.sqrt_zero] at this
    exact abs_nonpos_iff.mp this
  have comp : IsCompact {x : ι → ℝ | far x = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq far_cont continuous_const) (Metric.isBounded_closedBall (x := 0) (r := 1) |>.subset fun x hx => ?_)
    rw [mem_closedBall_zero_iff]
    exact (norm_le_far x).trans (by rw [show far x = 1 from hx, Real.sqrt_one])
  have up : ∀ x : ι → ℝ, x ≠ 0 → far ((√(far x))⁻¹ • x) = 1 ∧ hold M₀ x = far x * hold M₀ ((√(far x))⁻¹ • x) := fun x hx => by
    have f0 : far x ≠ 0 := fun h => hx (zero x h)
    rw [far_times, hold_times, inv_pow, Real.sq_sqrt (far_nonneg x)]
    exact ⟨inv_mul_cancel₀ f0, by field_simp⟩
  rcases {x : ι → ℝ | far x = 1}.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, far, hold]
    · exact absurd (up x hx).1 (Set.eq_empty_iff_forall_notMem.mp h _)
  · obtain ⟨y, hy, least⟩ := comp.exists_isMinOn h (hold_cont M₀).continuousOn
    refine ⟨hold M₀ y, pos y fun h => ?_, fun x => ?_⟩
    · have : far y = 1 := hy
      simp [h, far] at this
    · by_cases hx : x = 0
      · simp [hx, far, hold]
      · rw [(up x hx).2, mul_comm]
        exact mul_le_mul_of_nonneg_left (least (up x hx).1) (far_nonneg x)

/-- The shape is at most a number times the squared distance. -/
theorem hold_high (M₀ : ι → ι → ℂ) : ∃ b, 0 ≤ b ∧ ∀ x : ι → ℝ, hold M₀ x ≤ b * far x := by
  refine ⟨∑ i, ∑ j, |(M₀ i j).im|, by positivity, fun x => ?_⟩
  rw [hold, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  calc |x i| * |(M₀ i j).im| * |x j| ≤ √(far x) * |(M₀ i j).im| * √(far x) := by gcongr <;> exact one_le x _
    _ = |(M₀ i j).im| * (√(far x) * √(far x)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (far_nonneg x)]

/-- On one line: a bell, added up over the whole numbers, is bounded wherever its middle is. -/
theorem line_bells {b : ℝ} (b0 : 0 < b) : ∃ C, 0 ≤ C ∧ ∀ (t : ℝ) (F : Finset ℤ), ∑ m ∈ F, Real.exp (-(b * (t - m) ^ 2)) ≤ C := by
  have r1 : Real.exp (-(b / 4)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have g := summable_geometric_of_lt_one (Real.exp_pos (-(b / 4))).le r1
  have s : Summable fun j : ℤ => Real.exp (-(b / 4)) ^ j.natAbs := Summable.of_nat_of_neg (by simpa using g) (by simpa using g)
  refine ⟨∑' j : ℤ, Real.exp (-(b / 4)) ^ j.natAbs, tsum_nonneg fun _ => by positivity, fun t F => ?_⟩
  refine le_trans ?_ (s.sum_le_tsum (F.map (Equiv.subRight (round t)).toEmbedding) fun _ _ => by positivity)
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply]
  have h := abs_sub_round t
  have n : (((m - round t).natAbs : ℕ) : ℝ) = |(m : ℝ) - round t| := by rw [Nat.cast_natAbs]; push_cast; rfl
  rw [n]
  have q : |(m : ℝ) - round t| ≤ 4 * (t - m) ^ 2 := by
    rcases eq_or_ne m (round t) with e | e
    · rw [e, sub_self, abs_zero]; positivity
    · have one : (1 : ℝ) ≤ |(m : ℝ) - round t| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr e)
      have tri : |(m : ℝ) - round t| ≤ |t - m| + |t - round t| := by
        rw [abs_sub_comm t m]; exact abs_sub_le _ _ _
      have half : |(m : ℝ) - round t| ≤ 2 * |t - m| := by linarith
      calc |(m : ℝ) - round t| ≤ |(m : ℝ) - round t| ^ 2 := by nlinarith
        _ ≤ (2 * |t - m|) ^ 2 := by gcongr
        _ = 4 * (t - m) ^ 2 := by rw [mul_pow, sq_abs]; ring
  nlinarith

/-- In several variables: a bell, added up over the grid of whole numbers, is bounded wherever its middle is. -/
theorem bells {b : ℝ} (b0 : 0 < b) : ∃ C, 0 ≤ C ∧ ∀ (t : ι → ℝ) (F : Finset (ι → ℤ)), ∑ m ∈ F, Real.exp (-(b * far fun i => t i - m i)) ≤ C := by
  classical
  obtain ⟨C, C0, hC⟩ := line_bells b0
  refine ⟨C ^ Fintype.card ι, by positivity, fun t F => ?_⟩
  have e : ∀ m : ι → ℤ, Real.exp (-(b * far fun i => t i - m i)) = ∏ i, Real.exp (-(b * (t i - m i) ^ 2)) := fun m => by
    rw [← Real.exp_sum, far, Finset.mul_sum, Finset.sum_neg_distrib]
  obtain ⟨G, hG⟩ : ∃ G : ι → Finset ℤ, G = fun i => F.image fun m => m i := ⟨_, rfl⟩
  have sub : F ⊆ Fintype.piFinset G := fun m hm => Fintype.mem_piFinset.mpr fun i => by rw [hG]; exact Finset.mem_image_of_mem (fun m : ι → ℤ => m i) hm
  have swap : ∏ i, ∑ j ∈ G i, Real.exp (-(b * (t i - j) ^ 2)) = ∑ m ∈ Fintype.piFinset G, ∏ i, Real.exp (-(b * (t i - m i) ^ 2)) := Finset.prod_univ_sum G fun i (j : ℤ) => Real.exp (-(b * (t i - j) ^ 2))
  have small : ∏ i, ∑ j ∈ G i, Real.exp (-(b * (t i - j) ^ 2)) ≤ ∏ _i : ι, C := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) fun i _ => hC (t i) _
  rw [Finset.sum_congr rfl fun m _ => e m]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le).trans ?_
  rw [← swap]
  exact small.trans_eq (by rw [Finset.prod_const, Finset.card_univ])

/-- The distances in front cost half of the bell. -/
theorem front_bell (n : ℕ) {μ : ℝ} (μ0 : 0 < μ) {K : ℝ} (K0 : 0 ≤ K) {l : List ι} (hl : l.length = n) (x : ι → ℝ) :
    front K l x ^ 2 * Real.exp (-(μ * (K * far x))) ≤ n.factorial * (2 / μ) ^ n * Real.exp (-(μ / 2 * (K * far x))) := by
  have f0 := far_nonneg x
  have u0 : 0 ≤ K * far x := by positivity
  have a : front K l x ^ 2 ≤ (K * far x) ^ n := by
    rw [← sq_abs]
    calc |front K l x| ^ 2 ≤ (√K ^ l.length * √(far x) ^ l.length) ^ 2 := by gcongr; exact front_le K0 x l
      _ = (√K ^ 2 * √(far x) ^ 2) ^ n := by rw [hl]; ring
      _ = _ := by rw [Real.sq_sqrt K0, Real.sq_sqrt f0]
  have p := Real.pow_div_factorial_le_exp (μ / 2 * (K * far x)) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at p
  have b : (K * far x) ^ n ≤ n.factorial * (2 / μ) ^ n * Real.exp (μ / 2 * (K * far x)) := by
    calc (K * far x) ^ n = (2 / μ) ^ n * (μ / 2 * (K * far x)) ^ n := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ (2 / μ) ^ n * (Real.exp (μ / 2 * (K * far x)) * n.factorial) := by gcongr
      _ = _ := by ring
  calc _ ≤ n.factorial * (2 / μ) ^ n * Real.exp (μ / 2 * (K * far x)) * Real.exp (-(μ * (K * far x))) := by gcongr; exact a.trans b
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- In widths of the packet the grid of places is the grid of whole numbers. -/
theorem far_spot {K : ℝ} (K0 : 0 < K) (a₀ q : ι → ℝ) (m : ι → ℤ) : K * far (q - spot K a₀ m) = far fun i => √K * (q i - a₀ i) - m i := by
  have r := Real.sqrt_pos.mpr K0
  rw [far, far, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : √K * (q i - a₀ i) - m i = √K * (q - spot K a₀ m) i := by rw [Pi.sub_apply, spot]; field_simp; ring
  rw [e, mul_pow, Real.sq_sqrt K0.le]

/-- **All places.** At each point the squares of the packets at all places of the grid add up to at most a fixed number. The number depends only on the shape, on the number of distances in front, and on the number of variables. -/
theorem all_places {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (q a₀ : ι → ℝ) (F : Finset (ι → ℤ)) (l : List ι), l.length = n →
      ∑ m ∈ F, front K l (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) ≤ C := by
  obtain ⟨μ, μ0, hμ⟩ := hold_low pos
  obtain ⟨C, C0, hC⟩ := bells (ι := ι) (b := μ / 2) (by positivity)
  refine ⟨n.factorial * (2 / μ) ^ n * C, by positivity, fun K K1 q a₀ F l hl => ?_⟩
  have K0 : 0 < K := by linarith
  calc _ ≤ ∑ m ∈ F, n.factorial * (2 / μ) ^ n * Real.exp (-(μ / 2 * far fun i => √K * (q i - a₀ i) - m i)) := Finset.sum_le_sum fun m _ => by
        rw [← far_spot K0]
        refine le_trans ?_ (front_bell n μ0 K0.le hl (q - spot K a₀ m))
        have h := mul_le_mul_of_nonneg_left (hμ (q - spot K a₀ m)) K0.le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hC _ F

/-- Each point has a place of the grid near it. -/
theorem some_place {K : ℝ} (K0 : 0 < K) (a₀ q : ι → ℝ) : ∃ m : ι → ℤ, far (q - spot K a₀ m) ≤ Fintype.card ι / K := by
  refine ⟨fun i => round (√K * (q i - a₀ i)), ?_⟩
  rw [le_div_iff₀' K0, far_spot K0, far]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
  have := abs_sub_round (√K * (q i - a₀ i))
  rw [← sq_abs]
  nlinarith [abs_nonneg (√K * (q i - a₀ i) - round (√K * (q i - a₀ i)))]

/-- **Near its middle the packet is not small.** At each point near a place of the grid, the square of the packet at this place is at least a fixed number, as soon as `K` is large enough for the cut. Each point has such a place. -/
theorem near_place (M₀ : ι → ι → ℂ) {R : ℝ} (R0 : 0 < R) : ∃ c, 0 < c ∧ ∀ K, 1 ≤ K → 2 * Fintype.card ι / R ^ 2 ≤ K → ∀ q a₀ : ι → ℝ,
    (∃ m : ι → ℤ, far (q - spot K a₀ m) ≤ Fintype.card ι / K) ∧
      ∀ m : ι → ℤ, far (q - spot K a₀ m) ≤ Fintype.card ι / K → c ≤ Real.exp (-(K * hold M₀ (q - spot K a₀ m))) * cut R (far (q - spot K a₀ m)) ^ 2 := by
  obtain ⟨b, b0, hb⟩ := hold_high M₀
  refine ⟨Real.exp (-(b * Fintype.card ι)), Real.exp_pos _, fun K K1 hK q a₀ => ⟨some_place (by linarith) a₀ q, fun m hm => ?_⟩⟩
  have K0 : 0 < K := by linarith
  have near : far (q - spot K a₀ m) ≤ R ^ 2 / 2 := hm.trans (by
    rw [div_le_iff₀ (by positivity)] at hK
    rw [div_le_iff₀ K0]
    linarith)
  rw [(cut_near R0 near).1, one_pow, mul_one]
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  rw [le_div_iff₀' K0] at hm
  calc K * hold M₀ (q - spot K a₀ m) ≤ K * (b * far (q - spot K a₀ m)) := by gcongr; exact hb _
    _ = b * (K * far (q - spot K a₀ m)) := by ring
    _ ≤ _ := by gcongr
end

section
open MeasureTheory Set Topology Function Movingwave Goodwave Historywave Anypart Manystarts

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [InnerProductSpace ℂ W] in
/-- The square of the packet times the state can be integrated. -/
theorem share_int {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) (l : List ι) (a : ι → ℝ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) : Integrable fun q => share K R M₀ l (q - a) * ‖Ψ q‖ ^ 2 := by
  refine box_integrable (δ := R) (a := a) (((share_cont K R M₀ l).comp (by fun_prop)).mul (by fun_prop)) fun q hq => ?_
  rw [share_out R0 K M₀ l (x := q - a) (box_far R0 hq), zero_mul]

/-- **All starts together.** What the packets with finitely many starts of the grid say, squared and added up, is at most a fixed number times the whole of the state on a set that contains their balls. The number does not depend on the state, on `K`, on how the grid lies, or on how many starts there are. -/
theorem all_starts [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) (m₀ : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B →
      (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) → ∀ l : List ι, l.length ≤ m₀ →
        ∑ z ∈ F, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) l‖ ^ 2 ≤ C * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  classical
  choose C C0 hC using fun n => all_places pos n
  refine ⟨(4 * R) ^ Fintype.card ι * ∑ n ∈ Finset.range (m₀ + 1), C n, mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => C0 n), fun K K1 Ψ cΨ a₀ k₀ F B mB iB inside l hl => ?_⟩
  have most : C l.length ≤ ∑ n ∈ Finset.range (m₀ + 1), C n := Finset.single_le_sum (fun n _ => C0 n) (Finset.mem_range.mpr (by omega))
  have pair : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun z hz => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  have inB : ∀ m ∈ F.image Prod.fst, ∫ q, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 = ∫ q in B, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := fun m hm => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
    rw [share_out R0 K M₀ l (le_of_not_ge fun h => hq (inside z hz h)), zero_mul]
  calc _ ≤ ∑ z ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) l‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg pair fun _ _ _ => by positivity
    _ = ∑ m ∈ F.image Prod.fst, ∑ n ∈ F.image Prod.snd, ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) l‖ ^ 2 := Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ F.image Prod.fst, (4 * R) ^ Fintype.card ι * ∫ q in B, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := Finset.sum_le_sum fun m hm => by
        rw [← inB m hm]
        exact sum_le_hasSum _ (fun _ _ => by positivity) (all_momenta K1 R0 M₀ cΨ (spot K a₀ m) k₀ l)
    _ = (4 * R) ^ Fintype.card ι * ∫ q in B, ∑ m ∈ F.image Prod.fst, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := by
        rw [← Finset.mul_sum, integral_finset_sum _ fun m _ => (share_int R0 K M₀ l _ cΨ).integrableOn]
    _ ≤ (4 * R) ^ Fintype.card ι * ∫ q in B, (∑ n ∈ Finset.range (m₀ + 1), C n) * ‖Ψ q‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finset_sum _ fun m _ => (share_int R0 K M₀ l _ cΨ).integrableOn) (iB.const_mul _) fun q => ?_) (by positivity)
        beta_reduce
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum fun m _ => ?_) ((hC _ K K1 q a₀ (F.image Prod.fst) l rfl).trans most)) (by positivity)
        rw [share]
        have c1 : cut R (far (q - spot K a₀ m)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (cut_le R _).1
        exact mul_le_of_le_one_right (by positivity) c1
    _ = _ := by rw [integral_const_mul, mul_assoc]

/-- **Nothing is missed.** Take all momenta of the grid, and all places of the grid near a closed and bounded set. What the packets say there, squared and added up, is at least a fixed part of the whole of the state on this set. -/
theorem nothing_missed [CompleteSpace W] (M₀ : ι → ι → ℂ) {R : ℝ} (R0 : 0 < R) :
    ∃ c K₀, 0 < c ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ (a₀ k₀ : ι → ℝ) (Q : Set (ι → ℝ)), IsCompact Q → ∀ F : Finset (ι → ℤ),
      (∀ m : ι → ℤ, (∃ q ∈ Q, far (q - spot K a₀ m) ≤ Fintype.card ι / K) → m ∈ F) →
        (∀ m, Summable fun n : ι → ℤ => ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2) ∧
          c * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ m ∈ F, ∑' n : ι → ℤ, ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2 := by
  obtain ⟨c, c0, hc⟩ := near_place M₀ R0
  refine ⟨(4 * R) ^ Fintype.card ι * c, max 1 (2 * Fintype.card ι / R ^ 2), by positivity, le_max_left _ _, fun K hK Ψ cΨ a₀ k₀ Q cQ F hF => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have h := fun m => all_momenta K1 R0 M₀ cΨ (spot K a₀ m) k₀ []
  have s0 : ∀ m q, 0 ≤ share K R M₀ [] (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := fun m q => mul_nonneg (share_nonneg _ _ _ _ _) (by positivity)
  refine ⟨fun m => (h m).summable, ?_⟩
  calc (4 * R) ^ Fintype.card ι * c * ∫ q in Q, ‖Ψ q‖ ^ 2 = (4 * R) ^ Fintype.card ι * ∫ q in Q, c * ‖Ψ q‖ ^ 2 := by rw [integral_const_mul, mul_assoc]
    _ ≤ (4 * R) ^ Fintype.card ι * ∫ q in Q, ∑ m ∈ F, share K R M₀ [] (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((by fun_prop : Continuous fun q => c * ‖Ψ q‖ ^ 2).continuousOn.integrableOn_compact cQ) (integrable_finset_sum _ fun m _ => (share_int R0 K M₀ [] _ cΨ).integrableOn) cQ.measurableSet fun q hq => ?_) (by positivity)
        obtain ⟨⟨m, hm⟩, low⟩ := hc K K1 ((le_max_right _ _).trans hK) q a₀
        refine le_trans ?_ (Finset.single_le_sum (f := fun m => share K R M₀ [] (q - spot K a₀ m) * ‖Ψ q‖ ^ 2) (fun m _ => s0 m q) (hF m ⟨q, hq, hm⟩))
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [share, front_nil, one_pow, one_mul]
        exact low m hm
    _ ≤ (4 * R) ^ Fintype.card ι * ∑ m ∈ F, ∫ q, share K R M₀ [] (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := by
        rw [integral_finset_sum _ fun m _ => (share_int R0 K M₀ [] _ cΨ).integrableOn]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => setIntegral_le_integral (share_int R0 K M₀ [] _ cΨ) (Filter.Eventually.of_forall fun q => s0 m q)) (by positivity)
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => (h m).tsum_eq.symm
end

section
open MeasureTheory Set Topology Function Movingwave Goodwave Historywave Anypart Manystarts

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W]

/-- The square of an integral over a set is at most the size of the set times the integral of the square. -/
theorem square_in {S : Set (ι → ℝ)} {v : ℝ} (hv : volume.real S ≤ v) (fin : volume S ≠ ⊤) {f : (ι → ℝ) → ℝ} (i : IntegrableOn f S) (i₂ : IntegrableOn (fun q => f q ^ 2) S) : (∫ q in S, f q) ^ 2 ≤ v * ∫ q in S, f q ^ 2 := by
  have J0 : 0 ≤ ∫ q in S, f q ^ 2 := integral_nonneg fun _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv J0)
  have key : ∀ t : ℝ, 0 ≤ (∫ q in S, f q ^ 2) - 2 * t * (∫ q in S, f q) + t ^ 2 * volume.real S := fun t => by
    have ic : IntegrableOn (fun _ : ι → ℝ => t ^ 2) S := integrableOn_const fin
    have e : ∫ q in S, (f q - t) ^ 2 = (∫ q in S, f q ^ 2) - 2 * t * (∫ q in S, f q) + t ^ 2 * volume.real S := by
      have : ∀ q, (f q - t) ^ 2 = f q ^ 2 - 2 * t * f q + t ^ 2 := fun q => by ring
      simp only [this]
      have ib : IntegrableOn (fun q => 2 * t * f q) S := i.const_mul _
      have id : IntegrableOn (fun q => f q ^ 2 - 2 * t * f q) S := i₂.sub ib
      rw [integral_add id ic, integral_sub i₂ ib, integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real S)]
    rw [← e]
    exact integral_nonneg fun _ => by positivity
  have v0 : 0 ≤ volume.real S := measureReal_nonneg
  rcases v0.eq_or_lt with h | h
  · have z : ∫ q in S, f q = 0 := by
      rw [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff fin).mp h.symm), integral_zero_measure]
    rw [z, ← h]; simp
  · have := key ((∫ q in S, f q) / volume.real S)
    have e : (∫ q in S, f q ^ 2) - 2 * ((∫ q in S, f q) / volume.real S) * (∫ q in S, f q) + ((∫ q in S, f q) / volume.real S) ^ 2 * volume.real S = (∫ q in S, f q ^ 2) - (∫ q in S, f q) ^ 2 / volume.real S := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h] at this
    linarith

/-- **The weight, squared.** The square of the weight of the state near a history at one moment is at most a number times the whole of the state there. The number depends only on the size of the packet, on `R` and on the number of variables. -/
theorem weight_square {R : ℝ} (R0 : 0 ≤ R) {K : ℝ} (K0 : 0 ≤ K) {c₁ : ℝ} {q₀ : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {s : ℝ} (hc : ‖c s‖ ≤ c₁) (held : ∀ x, 0 ≤ hold (M s) x) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ)
    {B : Set (ι → ℝ)} (iB : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B) (inside : {q | far (q - q₀ s) ≤ R ^ 2} ⊆ B) :
    weight K R q₀ M c Ψ s ^ 2 ≤ c₁ ^ 2 * (2 * R) ^ Fintype.card ι * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  have c0 : 0 ≤ c₁ := (norm_nonneg _).trans hc
  obtain ⟨S, hS⟩ : ∃ S, S = {q : ι → ℝ | far (q - q₀ s) ≤ R ^ 2} := ⟨_, rfl⟩
  have closed : IsClosed S := by rw [hS]; exact isClosed_le (far_cont.comp (by fun_prop)) continuous_const
  have sub : S ⊆ Metric.closedBall (q₀ s) R := fun q hq => by
    rw [hS] at hq
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_far _).trans (by rw [← Real.sqrt_sq R0]; exact Real.sqrt_le_sqrt hq)
  have comp : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset closed sub
  have size : volume.real S ≤ (2 * R) ^ Fintype.card ι := by
    refine (measureReal_mono sub measure_closedBall_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Real.volume_pi_closedBall _ R0, ENNReal.toReal_ofReal (by positivity)]
  have i : ∀ {g : (ι → ℝ) → ℝ}, Continuous g → IntegrableOn g S := fun cg => cg.continuousOn.integrableOn_compact comp
  have w0 : 0 ≤ weight K R q₀ M c Ψ s := integral_nonneg fun _ => by positivity
  have hm := hold_cont (M s)
  have step : weight K R q₀ M c Ψ s ≤ c₁ * ∫ q in S, ‖Ψ q‖ := by
    rw [weight, ← hS, ← integral_const_mul]
    refine integral_mono (i (by fun_prop)) (i (by fun_prop)) fun q => ?_
    beta_reduce
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have e1 : Real.exp (-(K / 4 * hold (M s) (q - q₀ s))) ≤ 1 := Real.exp_le_one_iff.mpr (by have := held (q - q₀ s); rw [neg_nonpos]; positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _) e1).trans hc
  calc _ ≤ (c₁ * ∫ q in S, ‖Ψ q‖) ^ 2 := by gcongr
    _ = c₁ ^ 2 * (∫ q in S, ‖Ψ q‖) ^ 2 := by ring
    _ ≤ c₁ ^ 2 * ((2 * R) ^ Fintype.card ι * ∫ q in S, ‖Ψ q‖ ^ 2) := by
        gcongr; exact square_in size comp.measure_ne_top (i (by fun_prop)) (i (by fun_prop))
    _ ≤ c₁ ^ 2 * ((2 * R) ^ Fintype.card ι * ∫ q in B, ‖Ψ q‖ ^ 2) := by
        have := setIntegral_mono_set iB (Filter.Eventually.of_forall fun _ => by positivity) (hS ▸ inside : S ⊆ B).eventuallyLE
        gcongr
    _ = _ := by ring

/-- The whole numbers that a grid with the distance `h` has in a short piece: finitely many, and at most the length over `h` and one more. -/
theorem few {ρ h : ℝ} (ρ0 : 0 ≤ ρ) (h0 : 0 < h) (s : ℝ) : ∃ G : Finset ℤ, (G.card : ℝ) ≤ 2 * ρ / h + 1 ∧ ∀ j : ℤ, |s + h * j| ≤ ρ → j ∈ G := by
  refine ⟨Finset.Icc ⌈(-ρ - s) / h⌉ ⌊(ρ - s) / h⌋, ?_, fun j hj => ?_⟩
  · rw [Int.card_Icc]
    have a := Int.floor_le ((ρ - s) / h)
    have b := Int.le_ceil ((-ρ - s) / h)
    have d : (ρ - s) / h - (-ρ - s) / h = 2 * ρ / h := by field_simp; ring
    have e : (((⌊(ρ - s) / h⌋ + 1 - ⌈(-ρ - s) / h⌉).toNat : ℕ) : ℝ) = max ((⌊(ρ - s) / h⌋ : ℝ) + 1 - ⌈(-ρ - s) / h⌉) 0 := by
      have := Int.toNat_eq_max (⌊(ρ - s) / h⌋ + 1 - ⌈(-ρ - s) / h⌉)
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
    rw [e]
    exact max_le (by linarith) (by positivity)
  · obtain ⟨l, u⟩ := abs_le.mp hj
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ h0, le_div_iff₀ h0]
    exact ⟨by linarith, by linarith⟩

/-- The same in several variables. -/
theorem few_all {ρ h : ℝ} (ρ0 : 0 ≤ ρ) (h0 : 0 < h) (s : ι → ℝ) : ∃ G : Finset (ι → ℤ), (G.card : ℝ) ≤ (2 * ρ / h + 1) ^ Fintype.card ι ∧ ∀ j : ι → ℤ, (∀ i, |s i + h * j i| ≤ ρ) → j ∈ G := by
  classical
  choose G small all using fun i => few ρ0 h0 (s i)
  refine ⟨Fintype.piFinset G, ?_, fun j hj => Fintype.mem_piFinset.mpr fun i => all i _ (hj i)⟩
  rw [Fintype.card_piFinset, Nat.cast_prod]
  exact (Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => small i).trans_eq (by rw [Finset.prod_const, Finset.card_univ])

/-- The places of the grid in a bounded set are finitely many. -/
theorem places_few {A : Set (ι → ℝ)} (hA : Bornology.IsBounded A) {K : ℝ} (K0 : 0 < K) (a₀ : ι → ℝ) : {m : ι → ℤ | spot K a₀ m ∈ A}.Finite := by
  obtain ⟨ρ, ρ0, hρ⟩ := hA.exists_pos_norm_le
  obtain ⟨G, -, all⟩ := few_all ρ0.le (h := 1 / √K) (by positivity) a₀
  exact G.finite_toSet.subset fun m hm => all m fun i => (norm_le_pi_norm (spot K a₀ m) i).trans (hρ _ hm)

/-- **How many starts there are.** The starts of the grid with places and momenta in bounded sets are finitely many: at most a number times `√K ^ (3 N)`, where `N` is the number of variables. The number does not depend on how the grid lies. -/
theorem how_many {A P : Set (ι → ℝ)} (hA : Bornology.IsBounded A) (hP : Bornology.IsBounded P) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ a₀ k₀ : ι → ℝ, {z : (ι → ℤ) × (ι → ℤ) | spot K a₀ z.1 ∈ A ∧ push K R k₀ z.2 ∈ P}.Finite ∧
      ({z : (ι → ℤ) × (ι → ℤ) | spot K a₀ z.1 ∈ A ∧ push K R k₀ z.2 ∈ P}.ncard : ℝ) ≤ C * √K ^ (3 * Fintype.card ι) := by
  obtain ⟨ρ, ρ0, hρ⟩ := hA.exists_pos_norm_le
  obtain ⟨σ, σ0, hσ⟩ := hP.exists_pos_norm_le
  have π0 := Real.pi_pos
  refine ⟨((2 * ρ + 1) * (4 * σ * R / Real.pi + 1)) ^ Fintype.card ι, by positivity, fun K K1 a₀ k₀ => ?_⟩
  have K0 : 0 < K := by linarith
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  obtain ⟨G, cG, allG⟩ := few_all ρ0.le (h := 1 / √K) (by positivity) a₀
  obtain ⟨H, cH, allH⟩ := few_all σ0.le (h := Real.pi / (2 * R * K)) (by positivity) k₀
  have sub : {z : (ι → ℤ) × (ι → ℤ) | spot K a₀ z.1 ∈ A ∧ push K R k₀ z.2 ∈ P} ⊆ ↑(G ×ˢ H) := fun z hz => Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨allG _ fun i => (norm_le_pi_norm (spot K a₀ z.1) i).trans (hρ _ hz.1), allH _ fun i => (norm_le_pi_norm (push K R k₀ z.2) i).trans (hσ _ hz.2)⟩)
  refine ⟨(G ×ˢ H).finite_toSet.subset sub, ?_⟩
  have n := Set.ncard_le_ncard sub (G ×ˢ H).finite_toSet
  rw [Set.ncard_coe_finset, Finset.card_product] at n
  have a : 2 * ρ / (1 / √K) + 1 ≤ (2 * ρ + 1) * √K := by rw [div_div_eq_mul_div, div_one]; linarith
  have b : 2 * σ / (Real.pi / (2 * R * K)) + 1 ≤ (4 * σ * R / Real.pi + 1) * √K ^ 2 := by
    rw [Real.sq_sqrt K0.le]
    have : 2 * σ / (Real.pi / (2 * R * K)) = 4 * σ * R / Real.pi * K := by field_simp; ring
    rw [this]; linarith
  calc _ ≤ ((G.card * H.card : ℕ) : ℝ) := by exact_mod_cast n
    _ = (G.card : ℝ) * H.card := by push_cast; rfl
    _ ≤ (2 * ρ / (1 / √K) + 1) ^ Fintype.card ι * (2 * σ / (Real.pi / (2 * R * K)) + 1) ^ Fintype.card ι := by gcongr
    _ ≤ ((2 * ρ + 1) * √K) ^ Fintype.card ι * ((4 * σ * R / Real.pi + 1) * √K ^ 2) ^ Fintype.card ι := by gcongr
    _ = _ := by rw [← mul_pow, pow_mul, ← mul_pow]; congr 1; ring
end

#print axioms ripple_cont
#print axioms line_tones
#print axioms row_tones
#print axioms rim_zero
#print axioms box_integrable
#print axioms all_tones
#print axioms far_cont
#print axioms hold_cont
#print axioms share_cont
#print axioms share_nonneg
#print axioms share_out
#print axioms box_far
#print axioms begun_lens
#print axioms lens_cont
#print axioms lens_size
#print axioms lens_push
#print axioms all_momenta
#print axioms far_times
#print axioms hold_times
#print axioms hold_low
#print axioms hold_high
#print axioms line_bells
#print axioms bells
#print axioms front_bell
#print axioms far_spot
#print axioms all_places
#print axioms some_place
#print axioms near_place
#print axioms share_int
#print axioms all_starts
#print axioms nothing_missed
#print axioms square_in
#print axioms weight_square
#print axioms few
#print axioms few_all
#print axioms places_few
#print axioms how_many
end Manytones
