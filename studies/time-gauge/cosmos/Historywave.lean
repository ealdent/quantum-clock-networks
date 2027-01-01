import Manyorders
import Widths

/- **Histories, and the packet that goes along with one.**

A history (`History`) is a motion `q₀ s`, `p s` of the heavy variables by Hamilton's equations. For the variables of relativity these are Einstein's equations. Along each history there is a wave packet (`Packet`, `packets_exist`).

`told s` is the state seen through the packet at the moment `s` of the history. It answers the question what the content is if the heavy variables are found at `q₀ s` and move as `p s` says. Page and Wootters called such an answer the state of the rest under a condition on the clock. Here the clock is gravity itself.

`weight` is the weight of the whole state near the place `q₀ s`. It also counts parts of the state that move in another way.

**What is proved.** The packet has all the slopes that `Manyheavy.sees` asks for (`good`). -/
namespace Historywave
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The slope of the potential in the direction `i`. -/
noncomputable def hill (V : (ι → ℝ) → ℝ) (q : ι → ℝ) (i : ι) : ℝ := fderiv ℝ V q (along i)
/-- Half the bend of the potential. -/
noncomputable def bowl (V : (ι → ℝ) → ℝ) (q : ι → ℝ) (i j : ι) : ℝ := 1 / 4 * (fderiv ℝ (fderiv ℝ V) q (along i) (along j) + fderiv ℝ (fderiv ℝ V) q (along j) (along i))

omit [Fintype ι] in
/-- The bend is the same in both orders. -/
theorem bowl_even (V : (ι → ℝ) → ℝ) (q : ι → ℝ) (i j : ι) : bowl V q i j = bowl V q j i := by
  rw [bowl, bowl, add_comm (fderiv ℝ (fderiv ℝ V) q (along i) (along j))]

theorem hill_sum (V : (ι → ℝ) → ℝ) (q x : ι → ℝ) : fderiv ℝ V q x = ∑ i, hill V q i * x i := by
  conv_lhs => rw [steps x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm, hill]

theorem bowl_sum (V : (ι → ℝ) → ℝ) (q x : ι → ℝ) : 1 / 2 * fderiv ℝ (fderiv ℝ V) q x x = ∑ i, x i * ∑ j, bowl V q i j * x j := by
  obtain ⟨B, hB⟩ : ∃ B, B = fderiv ℝ (fderiv ℝ V) q := ⟨_, rfl⟩
  have a : B x x = ∑ i, ∑ j, x i * x j * B (along i) (along j) := by
    conv_lhs => rw [steps x]
    rw [map_sum (B (∑ i, x i • along i))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_sum, ContinuousLinearMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have b : B x x = ∑ i, ∑ j, x i * x j * B (along j) (along i) := by
    rw [a, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have c : 1 / 2 * B x x = 1 / 4 * B x x + 1 / 4 * B x x := by ring
  rw [← hB, c]
  nth_rewrite 1 [a]
  rw [b, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bowl, ← hB]
  ring

omit [DecidableEq ι] in
/-- The largest component is at most the distance. -/
theorem norm_le_far (x : ι → ℝ) : ‖x‖ ≤ √(far x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => one_le x i

omit [DecidableEq ι] in
/-- The neighbourhood of a history is bounded. -/
theorem tube {T R : ℝ} {q₀ : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) : IsCompact ((fun p : ℝ × (ι → ℝ) => q₀ p.1 + p.2) '' (Icc 0 T ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn ((cq.comp continuousOn_fst fun _ hp => hp.1).add continuousOn_snd)

/-- The value, the slope and the bend of the potential, as its first three orders. -/
theorem three_orders (V : (ι → ℝ) → ℝ) (q x : ι → ℝ) : left (V (q + x)) (V q) (hill V q) (bowl V q) x = V (q + x) - given V q 3 x := by
  have two : iteratedFDeriv ℝ 2 V q (fun _ => x) = fderiv ℝ (fderiv ℝ V) q x x := by rw [iteratedFDeriv_two_apply]
  rw [left, ← hill_sum, ← bowl_sum, given, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, two, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
  simp
  ring

/-! ### The history and the packet -/

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A history of the heavy variables**: Hamilton's equations with the potential `V` and the metric `η`. In relativity these are Einstein's equations. -/
structure History (η : ι → ℝ) (V : (ι → ℝ) → ℝ) (T : ℝ) (q₀ p : ℝ → ι → ℝ) : Prop where
  goes : ∀ s ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => q₀ s i) (η i * p s i) s
  pushed : ∀ s ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => p s i) (-(1 / 2) * hill V (q₀ s) i) s

omit [Fintype ι] in
theorem History.cont [Fintype ι] {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) : ContinuousOn q₀ (Icc 0 T) :=
  continuousOn_pi.mpr fun i s hs => (y.goes s hs i).continuousAt.continuousWithinAt

omit [Fintype ι] in
theorem History.cont_p [Fintype ι] {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) : ContinuousOn p (Icc 0 T) :=
  continuousOn_pi.mpr fun i s hs => (y.pushed s hs i).continuousAt.continuousWithinAt

/-- The equations for the width `M`, the number `c` and the phase `A` of a wave packet that moves along a history. -/
structure Packet (η : ι → ℝ) (V : (ι → ℝ) → ℝ) (T : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) : Prop where
  even : ∀ s i j, M s i j = M s j i
  width : ∀ s ∈ Icc 0 T, ∀ i j, HasDerivAt (fun s => M s i j) (-(∑ k, M s i k * η k * M s k j) - bowl V (q₀ s) i j) s
  number : ∀ s ∈ Icc 0 T, HasDerivAt c (-(1 / 2) * (∑ i, (η i : ℂ) * M s i i) * c s) s
  phase : ∀ s ∈ Icc 0 T, HasDerivAt A (1 / 2 * ∑ i, η i * p s i ^ 2 - 1 / 2 * V (q₀ s)) s
  held : ∃ m, 0 < m ∧ ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M s i j).im * x j

theorem hill_cont {V : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ 3 V) (i : ι) : Continuous fun q => hill V q i :=
  (smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem bowl_cont {V : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ 3 V) (i j : ι) : Continuous fun q => bowl V q i j := by
  have s1 : ContDiff ℝ 2 (fderiv ℝ V) := smooth.fderiv_right (by norm_num)
  have c := s1.continuous_fderiv (by norm_num)
  exact continuous_const.mul (((c.clm_apply continuous_const).clm_apply continuous_const).add ((c.clm_apply continuous_const).clm_apply continuous_const))

/-- **Along every history there is such a packet**, for every width that it can have at the start. -/
theorem packets_exist {η : ι → ℝ} {V : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ 3 V) {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i)
    (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) : ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Packet η V T q₀ p M c A := by
  have cq : Continuous (IccExtend T0 ((Icc 0 T).restrict q₀)) := (continuousOn_iff_continuous_restrict.mp y.cont).Icc_extend'
  have cp : Continuous (IccExtend T0 ((Icc 0 T).restrict p)) := (continuousOn_iff_continuous_restrict.mp y.cont_p).Icc_extend'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = IccExtend T0 ((Icc 0 T).restrict q₀) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = IccExtend T0 ((Icc 0 T).restrict p) := ⟨_, rfl⟩
  rw [← hQ] at cq
  rw [← hP] at cp
  have atQ : ∀ s ∈ Icc 0 T, Q s = q₀ s := fun s hs => by rw [hQ, IccExtend_of_mem T0 _ hs]; rfl
  have atP : ∀ s ∈ Icc 0 T, P s = p s := fun s hs => by rw [hP, IccExtend_of_mem T0 _ hs]; rfl
  obtain ⟨M, c, M0, c0, cn, even, dM, dc, pos⟩ := Widths.widths η (J := fun s => bowl V (Q s)) (fun i j => (bowl_cont smooth i j).comp cq) (fun s i j => bowl_even V (Q s) i j) even₀ wide
  have cA : Continuous fun s => 1 / 2 * ∑ i, η i * P s i ^ 2 - 1 / 2 * V (Q s) := by
    have := smooth.continuous
    fun_prop
  refine ⟨M, c, fun s => ∫ u in (0 : ℝ)..s, (1 / 2 * ∑ i, η i * P u i ^ 2 - 1 / 2 * V (Q u)), M0, c0, cn, intervalIntegral.integral_same, even, fun s hs i j => ?_, fun s _ => dc s, fun s hs => ?_, pos T⟩
  · have := dM s i j
    rwa [atQ s hs] at this
  · have := intervalIntegral.integral_hasDerivAt_right (cA.intervalIntegrable 0 s) cA.aestronglyMeasurable.stronglyMeasurableAtFilter cA.continuousAt
    rwa [atQ s hs, atP s hs] at this

/-- The sharpness of a packet with the width `M` at the distance `x`. -/
noncomputable def hold (M : ι → ι → ℂ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * (M i j).im * x j

/-- **The wave packet** at the moment `s` of the history: a number, a phase and a cut at the distance `R`. Its size falls off like `exp (-K hold / 2)`. -/
noncomputable def packet (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (q : ι → ℝ) : ℂ :=
  c s * (Complex.exp (Complex.I * K * (A s + ∑ i, (p s i : ℂ) * (q - q₀ s) i + 1 / 2 * ∑ i, ((q - q₀ s) i : ℂ) * ∑ j, M s i j * (q - q₀ s) j)) * (cut R (far (q - q₀ s)) : ℂ))

/-- **What the state says about the content at the moment `s` of the history**: the state seen through the packet. This is the state of the content under the condition that the heavy variables are found in the packet, in the sense of Page and Wootters. -/
noncomputable def told (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) : W := ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q

/-- **The weight of the state near the history** at the moment `s`. -/
noncomputable def weight (K R : ℝ) (q₀ : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (Ψ : (ι → ℝ) → W) (s : ℝ) : ℝ :=
  ∫ q in {q | far (q - q₀ s) ≤ R ^ 2}, ‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s))) * ‖Ψ q‖

omit [DecidableEq ι] in
theorem grip_hold (M : ι → ι → ℂ) (x : ι → ℝ) : grip (fun i j => (starRingEnd ℂ) (M i j)) x = hold M x := by
  rw [grip, hold, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bend, Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_mul_ofReal, Complex.conj_im]
  ring

omit [DecidableEq ι] in
/-- The packet as the wave one looks with. -/
theorem mirror (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (q : ι → ℝ) :
    (starRingEnd ℂ) (packet K R q₀ p M c A s q) = wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s) := by
  rw [packet, wave, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 3
  rw [phase]
  simp only [map_mul, map_add, map_sum, Complex.conj_I, Complex.conj_ofReal, bend, map_div₀, map_one, map_ofNat]
  ring

omit [DecidableEq ι] in
/-- A sum that is small at each point against a weight is small against the whole weight. -/
theorem weigh {R B : ℝ} {z : ι → ℝ} {g : (ι → ℝ) → W} {ρ : (ι → ℝ) → ℝ} (cρ : Continuous ρ) (near : ∀ q, far (q - z) ≤ R ^ 2 → ‖g q‖ ≤ B * ρ q) (out : ∀ q, R ^ 2 < far (q - z) → g q = 0) :
    ‖∫ q, g q‖ ≤ B * ∫ q in {q | far (q - z) ≤ R ^ 2}, ρ q := by
  have cf : Continuous fun q : ι → ℝ => far (q - z) := by unfold far; fun_prop
  have closed : IsClosed {q : ι → ℝ | far (q - z) ≤ R ^ 2} := isClosed_le cf continuous_const
  have bounded : IsCompact {q : ι → ℝ | far (q - z) ≤ R ^ 2} := by
    refine Metric.isCompact_of_isClosed_isBounded closed (Metric.isBounded_closedBall (x := z) (r := |R|) |>.subset fun q hq => ?_)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hq)
  have i : IntegrableOn (fun q => B * ρ q) {q : ι → ℝ | far (q - z) ≤ R ^ 2} := (by fun_prop : Continuous fun q => B * ρ q).continuousOn.integrableOn_compact bounded
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {q : ι → ℝ | far (q - z) ≤ R ^ 2}) fun q hq => out q (not_le.mp hq), ← integral_const_mul]
  exact norm_integral_le_of_norm_le i ((ae_restrict_iff' closed.measurableSet).mpr (Filter.Eventually.of_forall near))

/-! ### The theorem -/

omit [DecidableEq ι] in
/-- Everything in the wave changes continuously. -/
theorem wave_cont (K R : ℝ) : Continuous fun z : ℂ × ℝ × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => wave K R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have := cut_cont R
  unfold wave phase bend far
  fun_prop

omit [DecidableEq ι] in
theorem wave₁_cont (K R : ℝ) (i : ι) : Continuous fun z : ℂ × ℝ × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => wave₁ K R z.1 z.2.1 z.2.2.1 z.2.2.2.1 i z.2.2.2.2 := by
  have := cut_cont R
  have := cut₁_cont R
  unfold wave₁ side phase bend far
  fun_prop

omit [DecidableEq ι] in
theorem wave₂_cont (K R : ℝ) (i : ι) : Continuous fun z : ℂ × ℝ × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => wave₂ K R z.1 z.2.1 z.2.2.1 z.2.2.2.1 i z.2.2.2.2 := by
  have := cut_cont R
  have := cut₁_cont R
  have := cut₂_cont R
  unfold wave₂ side side₁ phase bend far
  fun_prop

omit [DecidableEq ι] in
theorem wave'_cont (K R : ℝ) (η : ι → ℝ) : Continuous fun z : (ℂ × ℝ × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ)) × ℝ × (ι → ℝ) × (ι → ι → ℝ) =>
    wave' K R z.1.1 (-(1 / 2) * ∑ i, (η i : ℂ) * z.1.2.2.2.1 i i) z.1.2.1 (1 / 2 * ∑ i, η i * z.1.2.2.1 i ^ 2 - 1 / 2 * z.2.1) z.1.2.2.1 (fun i => -(1 / 2) * z.2.2.1 i) (fun i => η i * z.1.2.2.1 i) z.1.2.2.2.1
      (fun i j => -(∑ k, z.1.2.2.2.1 i k * η k * z.1.2.2.2.1 k j) - z.2.2.2 i j) z.1.2.2.2.2 := by
  have := cut_cont R
  have := cut₁_cont R
  unfold wave' turns phase bend far
  fun_prop

/-- The slope of the packet, as one looks with it, along the history. -/
noncomputable def packet' (K R : ℝ) (η : ι → ℝ) (V : (ι → ℝ) → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (q : ι → ℝ) : ℂ :=
  wave' K R ((starRingEnd ℂ) (c s)) (-(1 / 2) * ∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i)) (A s) (1 / 2 * ∑ i, η i * p s i ^ 2 - 1 / 2 * V (q₀ s)) (p s) (fun i => -(1 / 2) * hill V (q₀ s) i) (fun i => η i * p s i)
    (fun i j => (starRingEnd ℂ) (M s i j)) (fun i j => -(∑ k, (starRingEnd ℂ) (M s i k) * η k * (starRingEnd ℂ) (M s k j)) - bowl V (q₀ s) i j) (q - q₀ s)
/-- Its slope in the direction `i`. -/
noncomputable def packet₁ (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (i : ι) (s : ℝ) (q : ι → ℝ) : ℂ := wave₁ K R ((starRingEnd ℂ) (c s)) (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) i (q - q₀ s)
/-- Its second slope in the direction `i`. -/
noncomputable def packet₂ (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (i : ι) (s : ℝ) (q : ι → ℝ) : ℂ := wave₂ K R ((starRingEnd ℂ) (c s)) (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) i (q - q₀ s)

/-- **The packet is a good wave to look with.** -/
theorem good {η : ι → ℝ} {V : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ 3 V) {T R : ℝ} (R0 : 0 < R) (K : ℝ) {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    Look T ((fun z : ℝ × (ι → ℝ) => q₀ z.1 + z.2) '' (Icc 0 T ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)) along (fun s q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (packet' K R η V q₀ p M c A) (packet₁ K R q₀ p M c A) (packet₂ K R q₀ p M c A) := by
  have conj := Complex.continuous_conj
  have cc : ContinuousOn (fun z : ℝ × (ι → ℝ) => (starRingEnd ℂ) (c z.1)) (Icc 0 T ×ˢ univ) := fun z hz => (conj.continuousAt.comp ((pk.number z.1 hz.1).continuousAt.comp continuousAt_fst)).continuousWithinAt
  have cA : ContinuousOn (fun z : ℝ × (ι → ℝ) => A z.1) (Icc 0 T ×ˢ univ) := fun z hz => ((pk.phase z.1 hz.1).continuousAt.comp continuousAt_fst).continuousWithinAt
  have cp : ContinuousOn (fun z : ℝ × (ι → ℝ) => p z.1) (Icc 0 T ×ˢ univ) := y.cont_p.comp continuousOn_fst fun z hz => hz.1
  have cq : ContinuousOn (fun z : ℝ × (ι → ℝ) => q₀ z.1) (Icc 0 T ×ˢ univ) := y.cont.comp continuousOn_fst fun z hz => hz.1
  have cM : ContinuousOn (fun z : ℝ × (ι → ℝ) => fun i j => (starRingEnd ℂ) (M z.1 i j)) (Icc 0 T ×ˢ univ) := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun z hz =>
    (conj.continuousAt.comp ((pk.width z.1 hz.1 i j).continuousAt.comp continuousAt_fst)).continuousWithinAt
  have cx : ContinuousOn (fun z : ℝ × (ι → ℝ) => z.2 - q₀ z.1) (Icc 0 T ×ˢ univ) := continuousOn_snd.sub cq
  have all := cc.prodMk (cA.prodMk (cp.prodMk (cM.prodMk cx)))
  have cV : ContinuousOn (fun z : ℝ × (ι → ℝ) => V (q₀ z.1)) (Icc 0 T ×ˢ univ) := smooth.continuous.comp_continuousOn cq
  have cV₁ : ContinuousOn (fun z : ℝ × (ι → ℝ) => fun i => hill V (q₀ z.1) i) (Icc 0 T ×ˢ univ) := continuousOn_pi.mpr fun i => (hill_cont smooth i).comp_continuousOn cq
  have cJ : ContinuousOn (fun z : ℝ × (ι → ℝ) => fun i j => bowl V (q₀ z.1) i j) (Icc 0 T ×ˢ univ) := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (bowl_cont smooth i j).comp_continuousOn cq
  have out : ∀ s ∈ Icc 0 T, ∀ q ∉ ((fun z : ℝ × (ι → ℝ) => q₀ z.1 + z.2) '' (Icc 0 T ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)), cut R (far (q - q₀ s)) = 0 ∧ cut₁ R (far (q - q₀ s)) = 0 ∧ cut₂ R (far (q - q₀ s)) = 0 := fun s hs q hq => by
    refine cut_far R0 (not_lt.mp fun h => hq ⟨(s, q - q₀ s), ⟨hs, ?_⟩, by simp⟩)
    rw [mem_closedBall_zero_iff]
    exact (norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h.le)
  have even : ∀ s i j, (starRingEnd ℂ) (M s i j) = (starRingEnd ℂ) (M s j i) := fun s i j => by rw [pk.even s i j]
  refine ⟨tube y.cont, ?_, ?_, fun i => ?_, fun i => ?_, fun s hs q hq => ?_, fun s hs q hq => ?_, fun i s hs q hq => ?_, fun i s hs q hq => ?_, fun s hs q => ?_, fun i s hs q => ?_, fun i s hs => ?_⟩
  · simp only [mirror]
    exact (wave_cont K R).comp_continuousOn all
  · exact (wave'_cont K R η).comp_continuousOn (all.prodMk (cV.prodMk (cV₁.prodMk cJ)))
  · exact (wave₁_cont K R i).comp_continuousOn all
  · exact (wave₂_cont K R i).comp_continuousOn all
  · obtain ⟨z, -, -⟩ := out s hs q hq
    simp [mirror, wave, z]
  · obtain ⟨z, z₁, -⟩ := out s hs q hq
    simp [packet', wave', z, z₁]
  · obtain ⟨z, z₁, -⟩ := out s hs q hq
    simp [packet₁, wave₁, side, z, z₁]
  · obtain ⟨z, z₁, z₂⟩ := out s hs q hq
    simp [packet₂, wave₂, side, side₁, z, z₁, z₂]
  · simp only [mirror]
    have bar : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' s → HasDerivAt (fun s => (starRingEnd ℂ) (f s)) ((starRingEnd ℂ) f') s := fun h => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
    refine wave_moves (c := fun s => (starRingEnd ℂ) (c s)) (A := A) (p := p) (N := fun s i j => (starRingEnd ℂ) (M s i j)) (even s) ?_ (pk.phase s hs) (y.pushed s hs) (fun i j => ?_) (y.goes s hs) q
    · refine (bar (pk.number s hs)).congr_deriv ?_
      simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal]
    · refine (bar (pk.width s hs i j)).congr_deriv ?_
      simp only [map_sub, map_neg, map_sum, map_mul, Complex.conj_ofReal]
  · have := wave_side K R ((starRingEnd ℂ) (c s)) (A := A s) (p := p s) (even s) (q₀ s) i q
    simpa only [mirror] using this
  · exact wave₁_side K R _ (even s) (q₀ s) i

#print axioms bowl_even
#print axioms hill_sum
#print axioms bowl_sum
#print axioms norm_le_far
#print axioms tube
#print axioms three_orders
#print axioms History.cont
#print axioms History.cont_p
#print axioms hill_cont
#print axioms bowl_cont
#print axioms packets_exist
#print axioms grip_hold
#print axioms mirror
#print axioms weigh
#print axioms wave_cont
#print axioms wave₁_cont
#print axioms wave₂_cont
#print axioms wave'_cont
#print axioms good
end Historywave
