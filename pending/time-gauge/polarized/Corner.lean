import Lumped
import Regained

/- **One row more gives the length.** The determinant with `2N` rows of the averages of the metric goes to `e^{2γ}`. Take one more row and one more column, for the first direction alone. The larger determinant is the smaller one times the least average of the metric over all polynomials that are the first direction in the middle. So the quotient of the two goes to the first entry of the metric at the event. With the logarithm `H` of this entry the larger determinant goes to `e^{H+2γ}`. -/
namespace Corner
open MeasureTheory Filter Topology Least Minors Leftover Twofold Offaxis Determinants Firm
open Matrix (fromBlocks)
open scoped ComplexConjugate Real InnerProductSpace NNReal ENNReal

/-- **An analytic function is near to polynomials**, evenly on the circle and with the same value in the middle. -/
theorem polynomials {f : ℂ → ℂ} (hf : Good f) {η : ℝ} (η0 : 0 < η) : ∃ (n : ℕ) (c : ℕ → ℂ), c 0 = f 0 ∧ ∀ θ, ‖∑ k ∈ Finset.range (n + 1), c k * rim θ ^ k - f (rim θ)‖ ≤ η := by
  have cf : ContinuousOn f (Metric.closedBall 0 1) := hf.continuousOn_ball
  have uc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous cf
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp uc (η / 2) (by positivity)
  let s : ℝ := 1 - min δ (1 / 2)
  have m0 : 0 < min δ (1 / 2) := lt_min δ0 (by norm_num)
  have m1 : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have s0 : 0 < s := by show 0 < 1 - min δ (1 / 2); linarith
  have s1 : s < 1 := by show 1 - min δ (1 / 2) < 1; linarith
  have close : ∀ θ, ‖f (s * rim θ) - f (rim θ)‖ ≤ η / 2 := fun θ => by
    have n : ‖rim θ‖ = 1 := by simp [rim]
    rw [← dist_eq_norm]
    refine hδ _ ?_ _ (rim_mem θ) ?_
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, n, Complex.norm_real, Real.norm_of_nonneg s0.le, mul_one]
      exact s1.le
    · rw [dist_eq_norm, show (s : ℂ) * rim θ - rim θ = ((s - 1 : ℝ) : ℂ) * rim θ by push_cast; ring, norm_mul, n, Complex.norm_real, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
      show 1 - (1 - min δ (1 / 2)) ≤ δ
      linarith [min_le_left δ (1 / 2)]
  let R : ℝ≥0 := ⟨(1 + s⁻¹) / 2, by positivity⟩
  have i1 : 1 < s⁻¹ := (one_lt_inv₀ s0).mpr s1
  have R1 : (1 : ℝ) < R := by show 1 < (1 + s⁻¹) / 2; linarith
  have R2 : (R : ℝ) * s < 1 := by
    show (1 + s⁻¹) / 2 * s < 1
    have : (1 + s⁻¹) / 2 * s = (s + 1) / 2 := by field_simp
    rw [this]; linarith
  have d : DifferentiableOn ℂ (fun z => f (s * z)) (Metric.closedBall 0 R) := by
    refine hf.differentiableOn.comp (by fun_prop) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le]
    calc s * ‖z‖ ≤ s * R := mul_le_mul_of_nonneg_left hz s0.le
      _ < 1 := by rwa [mul_comm]
  have p := d.hasFPowerSeriesOnBall (R := R) (by exact_mod_cast one_pos.trans R1)
  obtain ⟨m, hm1, hm2⟩ := exists_between R1
  let m' : ℝ≥0 := ⟨m, by linarith⟩
  have u := p.tendstoUniformlyOn (r' := m') (by exact_mod_cast hm2)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp u (η / 2) (by positivity)).exists_forall_of_atTop
  have term : ∀ z : ℂ, (cauchyPowerSeries (fun z => f (s * z)) 0 R).partialSum (n + 1) z = ∑ k ∈ Finset.range (n + 1), (cauchyPowerSeries (fun z => f (s * z)) 0 R).coeff k * z ^ k := fun z => by
    rw [FormalMultilinearSeries.partialSum]
    exact Finset.sum_congr rfl fun k _ => by rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  refine ⟨n, fun k => (cauchyPowerSeries (fun z => f (s * z)) 0 R).coeff k, ?_, fun θ => ?_⟩
  · have := p.coeff_zero fun _ => 1
    simp only [mul_zero] at this
    exact this
  · have a := hn (n + 1) (Nat.le_succ n) (rim θ) (by rw [Metric.mem_ball, dist_zero_right, show ‖rim θ‖ = 1 by simp [rim]]; exact hm1)
    rw [dist_comm, dist_eq_norm, term, zero_add] at a
    have := norm_sub_le_norm_sub_add_norm_sub (∑ k ∈ Finset.range (n + 1), (cauchyPowerSeries (fun z => f (s * z)) 0 R).coeff k * rim θ ^ k) (f (s * rim θ)) (f (rim θ))
    linarith [close θ]

/-- Two functions on the circle as one vector. -/
abbrev Rings := PiLp 2 fun _ : Bool => Circle

section seen
variable {μ : Bool → Bool → ℝ → ℂ} (cμ : ∀ a b, Continuous (μ a b)) (ρ τ : ℝ)

/-- The numbers of the state at a point of the circle. -/
noncomputable def sight (μ : Bool → Bool → ℝ → ℂ) (ρ τ : ℝ) (F : ℂ → Bool → ℂ) (d : Bool) (z : ℂ) : ℂ := ∑ a, μ a d (τ + ρ * z.re) * F z a

/-- The instant at a point of the circle. -/
theorem rim_re (θ : ℝ) : (rim θ).re = Real.cos θ := by rw [rim_exp, Complex.exp_ofReal_mul_I_re]

include cμ in
theorem sight_mild {F : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) (d : Bool) : Mild (sight μ ρ τ F d) := by
  refine continuous_finset_sum _ fun a _ => Continuous.mul ((cμ a d).comp ?_) (hF a)
  exact continuous_const.add (continuous_const.mul (Complex.continuous_re.comp rim_continuous))

/-- A trial, measured with the metric. -/
noncomputable def seen {F : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) : Rings := WithLp.toLp 2 fun d => on (sight μ ρ τ F d) (sight_mild cμ ρ τ hF d)

theorem seen_at {F : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) (d : Bool) : seen cμ ρ τ hF d = on (sight μ ρ τ F d) (sight_mild cμ ρ τ hF d) := rfl

/-- **The product of two trials is the average of the metric.** -/
theorem seen_inner {F G : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) (hG : ∀ a, Mild fun z => G z a) : ⟪seen cμ ρ τ hF, seen cμ ρ τ hG⟫_ℂ = against (shaped μ) (fun θ b => conj (F (rim θ) b.1) * G (rim θ) b.2) ρ τ := by
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun d _ => (congrArg₂ _ (seen_at cμ ρ τ hF d) (seen_at cμ ρ τ hG d)).trans (on_inner (sight_mild cμ ρ τ hF d) (sight_mild cμ ρ τ hG d))]
  have int : ∀ d ∈ (Finset.univ : Finset Bool), Integrable (fun θ => conj (sight μ ρ τ F d (rim θ)) * sight μ ρ τ G d (rim θ)) around := fun d _ => averaged ((Complex.continuous_conj.comp (sight_mild cμ ρ τ hF d)).mul (sight_mild cμ ρ τ hG d))
  rw [← integral_finset_sum _ int]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [sight, shaped, rim_re, Fintype.sum_prod_type, Fintype.sum_bool, map_add, map_mul]
  ring

theorem seen_norm {F : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) : ‖seen cμ ρ τ hF‖ ^ 2 = (average (shaped μ) F ρ τ).re := by
  have e : ⟪seen cμ ρ τ hF, seen cμ ρ τ hF⟫_ℂ = average (shaped μ) F ρ τ := (seen_inner cμ ρ τ hF hF).trans (average_trial _ _ _ _)
  rw [← e, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- A small trial has a small length. -/
theorem seen_small {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) {F : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) {η : ℝ} (η0 : 0 ≤ η) (h : ∀ θ a, ‖F (rim θ) a‖ ≤ η) : ‖seen cμ ρ τ hF‖ ≤ 4 * K * η := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bd true true 0)
  have one : ∀ d, ‖on (sight μ ρ τ F d) (sight_mild cμ ρ τ hF d)‖ ≤ 2 * K * η := fun d => on_small _ (by positivity) fun θ => by
    rw [sight, Fintype.sum_bool]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a := mul_le_mul (bd true d (τ + ρ * (rim θ).re)) (h θ true) (norm_nonneg _) K0
    have b := mul_le_mul (bd false d (τ + ρ * (rim θ).re)) (h θ false) (norm_nonneg _) K0
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, seen_at, seen_at]
  have a := pow_le_pow_left₀ (norm_nonneg _) (one true) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (one false) 2
  have : 0 ≤ (K * η) ^ 2 := by positivity
  nlinarith

theorem seen_sub {F G : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) (hG : ∀ a, Mild fun z => G z a) : seen cμ ρ τ hF - seen cμ ρ τ hG = seen cμ ρ τ (F := fun z a => F z a - G z a) fun a => Continuous.sub (hF a) (hG a) := by
  ext1 d
  rw [PiLp.sub_apply, seen_at, seen_at, seen_at, on_sub]
  refine on_same _ _ fun θ => ?_
  simp only [sight, mul_sub, Finset.sum_sub_distrib]

theorem seen_same {F G : ℂ → Bool → ℂ} (hF : ∀ a, Mild fun z => F z a) (hG : ∀ a, Mild fun z => G z a) (h : ∀ θ a, F (rim θ) a = G (rim θ) a) : seen cμ ρ τ hF = seen cμ ρ τ hG := by
  ext1 d
  rw [seen_at, seen_at]
  exact on_same _ _ fun θ => by simp only [sight, h]

theorem seen_sum {κ : Type*} [Fintype κ] {F : κ → ℂ → Bool → ℂ} (hF : ∀ k a, Mild fun z => F k z a) (c : κ → ℂ) : ∑ k, c k • seen cμ ρ τ (hF k) = seen cμ ρ τ (F := fun z a => ∑ k, c k * F k z a) fun a => continuous_finset_sum _ fun k _ => continuous_const.mul (hF k a) := by
  ext1 d
  have e : (∑ k, c k • seen cμ ρ τ (hF k)) d = ∑ k, c k • seen cμ ρ τ (hF k) d := map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Bool => Circle) d) _ _
  rw [e, seen_at]
  simp only [seen_at, on_smul]
  rw [on_sum Finset.univ fun k => (Mild.const (c k)).mul (sight_mild cμ ρ τ (hF k) d)]
  refine on_same _ _ fun θ => ?_
  simp only [sight, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

/-- The first direction. -/
def lone (_ : ℂ) (a : Bool) : ℂ := if a = false then 1 else 0

/-- The trials of the small determinant, multiplied by `z`. -/
noncomputable def climb (N : ℕ) (j : Fin N ⊕ Fin N) (z : ℂ) (a : Bool) : ℂ := z * step N j z a

theorem lone_mild (a : Bool) : Mild fun z => lone z a := continuous_const
theorem climb_mild (N : ℕ) (j : Fin N ⊕ Fin N) (a : Bool) : Mild fun z => climb N j z a := rim_continuous.mul (step_continuous N j a)

/-- The numbers of the rows. -/
def place (N : ℕ) : (Fin N ⊕ Fin N) ⊕ Unit ≃ Fin (N + N + 1) := (Equiv.sumCongr finSumFinEquiv finOneEquiv.symm).trans finSumFinEquiv

/-- All trials of the larger determinant. -/
noncomputable def taller (N : ℕ) (j : (Fin N ⊕ Fin N) ⊕ Unit) (z : ℂ) (a : Bool) : ℂ := Sum.elim (fun k => climb N k z a) (fun _ => lone z a) j

theorem taller_mild (N : ℕ) (j : (Fin N ⊕ Fin N) ⊕ Unit) (a : Bool) : Mild fun z => taller N j z a := by
  rcases j with k | k
  · exact climb_mild N k a
  · exact lone_mild a

/-- The weights of the larger determinant. -/
noncomputable def more (N : ℕ) (i j : Fin (N + N + 1)) (φ : ℝ) (b : Bool × Bool) : ℂ := conj (taller N ((place N).symm i) (rim φ) b.1) * taller N ((place N).symm j) (rim φ) b.2

theorem more_continuous (N : ℕ) (i j : Fin (N + N + 1)) (b : Bool × Bool) : Continuous fun φ => more N i j φ b := (Complex.continuous_conj.comp (taller_mild N _ b.1)).mul (taller_mild N _ b.2)

/-- The rows as vectors. -/
noncomputable def rungs (N : ℕ) (j : Fin N ⊕ Fin N) : Rings := seen cμ ρ τ (climb_mild N j)
noncomputable def peak : Rings := seen cμ ρ τ lone_mild

theorem rungs_det (N : ℕ) : (gram (rungs cμ ρ τ N) (rungs cμ ρ τ N)).det = classical (shaped μ) (mode N) (ρ, τ) := by
  have e : (Matrix.of fun i j => against (shaped μ) (mode N i j) ρ τ) = (gram (rungs cμ ρ τ N) (rungs cμ ρ τ N)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    show against (shaped μ) (mode N i j) ρ τ = ⟪seen cμ ρ τ _, seen cμ ρ τ _⟫_ℂ
    rw [seen_inner]
    refine congrArg (fun q => against (shaped μ) q ρ τ) (funext fun θ => funext fun b => ?_)
    have r := rim_conj θ
    simp only [climb, mode, map_mul]
    linear_combination (-(conj (step N (finSumFinEquiv.symm i) (rim θ) b.1) * step N (finSumFinEquiv.symm j) (rim θ) b.2)) * r
  show _ = (Matrix.of fun i j => against (shaped μ) (mode N i j) ρ τ).det
  rw [e, Matrix.det_submatrix_equiv_self]

/-- **One row more multiplies the determinant by a least length.** -/
theorem more_det {N : ℕ} (h : IsUnit (gram (rungs cμ ρ τ N) (rungs cμ ρ τ N)).det) : classical (shaped μ) (more N) (ρ, τ) = classical (shaped μ) (mode N) (ρ, τ) * ((‖rest (rungs cμ ρ τ N) (peak cμ ρ τ)‖ ^ 2 : ℝ) : ℂ) := by
  let f : Unit → Rings := fun _ => peak cμ ρ τ
  have e : (Matrix.of fun i j => against (shaped μ) (more N i j) ρ τ) = (fromBlocks (gram (rungs cμ ρ τ N) (rungs cμ ρ τ N)) (gram (rungs cμ ρ τ N) f) (gram f (rungs cμ ρ τ N)) (gram f f)).submatrix (place N).symm (place N).symm := by
    ext i j
    show against (shaped μ) (more N i j) ρ τ = _
    rw [Matrix.submatrix_apply]
    have k := seen_inner cμ ρ τ (taller_mild N ((place N).symm i)) (taller_mild N ((place N).symm j))
    refine Eq.trans k.symm ?_
    generalize (place N).symm i = i
    generalize (place N).symm j = j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have d := blocks h f (gram f f)
  rw [sub_self, zero_add, Matrix.det_unique (gram (fun i => rest (rungs cμ ρ τ N) (f i)) fun j => rest (rungs cμ ρ τ N) (f j)), rungs_det] at d
  show (Matrix.of fun i j => against (shaped μ) (more N i j) ρ τ).det = _
  rw [e, Matrix.det_submatrix_equiv_self, d]
  congr 1
  show ⟪rest _ (peak cμ ρ τ), rest _ (peak cμ ρ τ)⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- A combination of the rows is a trial. -/
noncomputable def mix (N : ℕ) (c : Fin N ⊕ Fin N → ℂ) (z : ℂ) (a : Bool) : ℂ := lone z a - ∑ j, c j * climb N j z a

theorem step_good (N : ℕ) (j : Fin N ⊕ Fin N) (a : Bool) : Good fun z => step N j z a := by
  have p : ∀ k : ℕ, Good fun z => z ^ k := fun k => (differentiable_id.pow k).diffContOnCl
  rcases j with k | k <;> cases a <;> simp only [step, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
  · exact p _
  · exact Good.const 0
  · exact Good.const 0
  · exact p _

theorem mix_trial (N : ℕ) (c : Fin N ⊕ Fin N → ℂ) : Trial (mix N c) (lone 0) where
  good a := by
    have i : Good fun z : ℂ => z := differentiable_id.diffContOnCl
    have s : Good fun z => ∑ j, -c j * climb N j z a := Good.sum fun j _ => (Good.const _).mul (i.mul (step_good N j a))
    have e : (fun z => mix N c z a) = fun z => lone 0 a + ∑ j, -c j * climb N j z a := funext fun z => by
      simp only [mix, lone, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [e]
    exact (Good.const (lone 0 a)).add s
  start := by
    funext a
    simp [mix, climb]

theorem mix_seen (N : ℕ) (c : Fin N ⊕ Fin N → ℂ) : peak cμ ρ τ - ∑ j, c j • rungs cμ ρ τ N j = seen cμ ρ τ fun a => ((mix_trial N c).good a).continuous := by
  simp only [peak, rungs]
  rw [seen_sum, seen_sub]

/-- A polynomial with the right value in the middle is such a combination. -/
theorem mix_polynomial {n N : ℕ} (hN : n ≤ N) (c : Bool → ℕ → ℂ) (h : ∀ a, c a 0 = lone 0 a) : ∃ d, ∀ z a, mix N d z a = ∑ k ∈ Finset.range (n + 1), c a k * z ^ k := by
  let g : Bool → ℕ → ℂ := fun a k => if k < n then -c a (k + 1) else 0
  refine ⟨Sum.elim (fun k => g false k) (fun k => g true k), fun z a => ?_⟩
  have s : ∀ a, ∑ k : Fin N, g a k * (z * z ^ (k : ℕ)) = -∑ k ∈ Finset.range n, c a (k + 1) * z ^ (k + 1) := fun a => by
    rw [Fin.sum_univ_eq_sum_range (fun k => g a k * (z * z ^ k)) N, ← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.range_mono hN)]
    · exact Finset.sum_congr rfl fun k hk => by simp only [g, if_pos (Finset.mem_range.mp hk)]; ring
    · intro k _ hk
      simp only [g, if_neg (fun h => hk (Finset.mem_range.mpr h)), zero_mul]
  rw [mix, Finset.sum_range_succ', h, Fintype.sum_sum_type, pow_zero, mul_one]
  cases a
  · simp only [Sum.elim_inl, Sum.elim_inr, climb, step, if_true, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero, add_zero, s]
    show lone z false - _ = _ + lone z false
    ring
  · simp only [Sum.elim_inl, Sum.elim_inr, climb, step, if_true, Bool.true_eq_false, if_false, mul_zero, Finset.sum_const_zero, zero_add, s]
    show lone z true - _ = _ + lone z true
    ring

/-- **The rest goes to the least length of all trials.** -/
theorem rest_limit {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) (h : ∀ᶠ N in atTop, IsUnit (gram (rungs cμ ρ τ N) (rungs cμ ρ τ N)).det) {L : ℝ} (hL : IsLeast {s : ℝ | ∃ p, Trial p (lone 0) ∧ s = (average (shaped μ) p ρ τ).re} L) :
    Tendsto (fun N => ‖rest (rungs cμ ρ τ N) (peak cμ ρ τ)‖) atTop (𝓝 √L) := by
  obtain ⟨⟨p, hp, e⟩, low⟩ := hL
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bd true true 0)
  have best : ‖seen cμ ρ τ fun a => (hp.good a).continuous‖ = √L := by rw [e, ← seen_norm cμ ρ τ fun a => (hp.good a).continuous, Real.sqrt_sq (norm_nonneg _)]
  have under : ∀ N, √L ≤ ‖rest (rungs cμ ρ τ N) (peak cμ ρ τ)‖ := fun N => by
    rw [Leftover.rest, mix_seen]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [seen_norm]
    exact low ⟨_, mix_trial N _, rfl⟩
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun N => ha.trans_le (under N), fun a ha => ?_⟩
  let η := (a - √L) / (2 * (4 * K + 1))
  have η0 : 0 < η := div_pos (by linarith) (by positivity)
  choose n c c0 near using fun b => polynomials (hp.good b) η0
  let m := max (n false) (n true)
  let c' : Bool → ℕ → ℂ := fun b k => if k ≤ n b then c b k else 0
  filter_upwards [h, eventually_ge_atTop m] with N hN hm
  obtain ⟨d, hd⟩ := mix_polynomial hm c' fun b => by
    show (if 0 ≤ n b then c b 0 else 0) = _
    rw [if_pos (Nat.zero_le _), c0, hp.start]
  have cut : ∀ b z, ∑ k ∈ Finset.range (m + 1), c' b k * z ^ k = ∑ k ∈ Finset.range (n b + 1), c b k * z ^ k := fun b z => by
    have le : n b ≤ m := by cases b; exacts [le_max_left _ _, le_max_right _ _]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ le))]
    · exact Finset.sum_congr rfl fun k hk => by simp only [c', if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hk
      simp only [c', if_neg (fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), zero_mul]
  have t := rest_least hN (peak cμ ρ τ) d
  rw [mix_seen] at t
  have u := norm_le_insert' (seen cμ ρ τ fun a => ((mix_trial N d).good a).continuous) (seen cμ ρ τ fun a => (hp.good a).continuous)
  rw [best, seen_sub] at u
  have v := seen_small cμ ρ τ bd (F := fun z b => mix N d z b - p z b) (fun b => Continuous.sub ((mix_trial N d).good b).continuous (hp.good b).continuous) η0.le fun θ b => by
    show ‖mix N d (rim θ) b - p (rim θ) b‖ ≤ η
    rw [hd, cut]
    exact near b θ
  have w : 4 * K * η < a - √L := by
    have : 4 * K * η = (a - √L) * (4 * K / (2 * (4 * K + 1))) := by simp only [η]; ring
    rw [this]
    refine mul_lt_of_lt_one_right (by linarith) ((div_lt_one (by positivity)).mpr (by linarith))
  linarith

include cμ in
/-- **The larger determinants, for every metric on the axis.** If the smaller ones go to `e^{2G}` and the least length of the first direction is `e^H`, the larger ones go to `e^{H + 2G}`. -/
theorem corner_from {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) {H G : ℝ} (lim : Tendsto (fun N => classical (shaped μ) (mode N) (ρ, τ)) atTop (𝓝 (Real.exp (2 * G) : ℂ))) (least : IsLeast {s : ℝ | ∃ p, Trial p (lone 0) ∧ s = (average (shaped μ) p ρ τ).re} (Real.exp H)) :
    Tendsto (fun N => classical (shaped μ) (more N) (ρ, τ)) atTop (𝓝 (Real.exp (H + 2 * G) : ℂ)) := by
  have pos : (Real.exp (2 * G) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have unit : ∀ᶠ N in atTop, IsUnit (gram (rungs cμ ρ τ N) (rungs cμ ρ τ N)).det := by
    filter_upwards [lim.eventually_ne pos] with N hN
    rw [rungs_det]
    exact isUnit_iff_ne_zero.mpr hN
  have r2 := (rest_limit cμ ρ τ bd unit least).pow 2
  rw [Real.sq_sqrt (Real.exp_pos _).le] at r2
  have t := lim.mul ((Complex.continuous_ofReal.tendsto _).comp r2)
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_comm (2 * _)] at t
  refine t.congr' ?_
  filter_upwards [unit] with N hN
  exact (more_det cμ ρ τ hN).symm
end seen

section state
variable {α ν ρ : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (ρ0 : 0 < ρ) (τ : ℝ)
include α0 ν0 ρ0

/-- **The larger determinants for the metric with both polarizations.** -/
theorem corner_limit : Tendsto (fun N => classical (Rated.axial α ν) (more N) (ρ, τ)) atTop (𝓝 (Real.exp (Entire.height α ν τ ρ + 2 * Tempo.tempo α ν ρ τ) : ℂ)) := by
  obtain ⟨K, bd⟩ := Twisted.tones_bounded α0 ν0
  have e : shaped (Turns.tones α ν) = Rated.axial α ν := by
    funext a b τ
    exact Twisted.shaped_tones α0 ν0 τ a b
  have least := Whirl.event_least α0 ν0 ρ0 τ (lone 0)
  have l : Whirl.long α ν ρ τ (lone 0) = Real.exp (Entire.height α ν τ ρ) := by
    rw [Entire.height, show Entire.entry α ν false false τ ρ = Whirl.event α ν false false ρ τ from rfl, Real.exp_log (Whirl.event_pos α0 ν0 ρ0 τ).1]
    simp [Whirl.long, lone]
  rw [l] at least
  have t := corner_from (Twisted.tones_continuous α0 ν0) ρ τ bd (H := Entire.height α ν τ ρ) (G := Tempo.tempo α ν ρ τ) (by rw [e]; exact Lumped.rate_limit α0 ν0 ρ0 τ) (by rw [e]; exact least)
  rwa [e] at t
end state

#print axioms polynomials
#print axioms rim_re
#print axioms sight_mild
#print axioms seen_at
#print axioms seen_inner
#print axioms seen_norm
#print axioms seen_small
#print axioms seen_sub
#print axioms seen_same
#print axioms seen_sum
#print axioms lone_mild
#print axioms climb_mild
#print axioms taller_mild
#print axioms more_continuous
#print axioms rungs_det
#print axioms more_det
#print axioms step_good
#print axioms mix_trial
#print axioms mix_seen
#print axioms mix_polynomial
#print axioms rest_limit
#print axioms corner_from
#print axioms corner_limit
end Corner
