import Fieldenergy

/- **The energy of the slopes of a state along the field.**

**What is proved.** The energy of a state at one size is at most a fixed number times its energy at another size (`plain`). The same holds for the slopes of the state along the field, divided by `K` (`slopes`). The change of the potential along the field is a source for them, and the bound does not depend on `K`. The state has only two slopes, so the slope along the field need not solve an equation itself. The proof uses the quotients of differences (`quotient`, `quotient_holds`), which do, and lets the difference go to zero.

**What this does not show.** The bound needs the energy of the slopes at one size. It is not shown that this is small for every state. -/
namespace Fieldslopes
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy

variable {n : ℕ}

/-! ### Part A. The energy and the energy of the slopes -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {α β m C κ : ℝ} {B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W} {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- **The energy from one size to another,** with a source. -/
theorem plain (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {S : (Fin (n + 1) → ℝ) → W} (cS : Continuous S) {k : Set (Fin n → ℝ)} (kc : IsCompact k) (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ (S q) q)
    (out : ∀ a ∈ Icc α β, ∀ f ∉ k, φ₁ 0 (join a f) = 0) {D : ℝ} (D0 : 0 ≤ D) (source : ∀ a ∈ Icc α β, κ⁻¹ ^ 2 * ∫ f in k, ‖S (join a f)‖ ^ 2 ≤ D) {a₀ a : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) :
    ∫ f in k, dens κ B φ φ₁ (join a f) ≤ Real.exp ((C + 1) * (β - α)) * ((∫ f in k, dens κ B φ φ₁ (join a₀ f)) + D) := by
  obtain ⟨σ, hσ, hend, inside⟩ := way h₀ ha
  have X : Cut (n := n) (fun _ => 1) fun _ _ => 0 := ⟨continuous_const, fun _ => continuous_const, fun _ _ => hasDerivAt_const _ _⟩
  have le := passes F κ0 t cS X kc h (abs_nonneg (a - a₀)) D0 hσ inside (fun s hs f hf => Or.inr (out _ (inside s hs) f hf)) (fun _ _ _ => zero_le_one) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun s hs => by simpa only [one_mul] using source _ (inside s hs))
  simp only [one_mul, hend] at le
  have E0 : 0 ≤ ∫ f in k, dens κ B φ φ₁ (join a₀ f) := integral_nonneg fun f => dens_low F φ φ₁ h₀
  refine le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith [F.grow]))) (by positivity))
  exact abs_sub_le_iff.mpr ⟨by linarith [ha.2, h₀.1], by linarith [ha.1, h₀.2]⟩

/-- The mean of a slope over a way of length `h` in the direction `e`. -/
noncomputable def mean {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : Fin m → ℝ) (g : (Fin m → ℝ) → W) (h : ℝ) (q : Fin m → ℝ) : W := ∫ t in (0 : ℝ)..1, g (q + (h * t) • e)

/-- The mean is continuous in the length and the point. -/
theorem mean_cont {m : ℕ} {e : Fin m → ℝ} {g : (Fin m → ℝ) → W} (c : Continuous g) : Continuous fun p : ℝ × (Fin m → ℝ) => mean e g p.1 p.2 := by
  unfold mean
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : ℝ × (Fin m → ℝ)) t => g (p.2 + (p.1 * t) • e)) (by unfold uncurry; fun_prop) 0 1

/-- The mean over no length is the slope itself. -/
theorem mean_zero [CompleteSpace W] {m : ℕ} (e : Fin m → ℝ) (g : (Fin m → ℝ) → W) (q : Fin m → ℝ) : mean e g 0 q = g q := by simp [mean]

/-- The mean of the slope is the quotient of the differences. -/
theorem mean_is [CompleteSpace W] {m : ℕ} {e : Fin m → ℝ} {g g' : (Fin m → ℝ) → W} (c : Continuous g') (d : Slope e g g') {h : ℝ} (h0 : h ≠ 0) (q : Fin m → ℝ) : mean e g' h q = h⁻¹ • (g (q + h • e) - g q) := by
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => h⁻¹ • g (q + (h * t) • e)) (g' (q + (h * t) • e)) t := fun t => by
    have := ((d.line q (h * t)).scomp t ((hasDerivAt_id t).const_mul h)).const_smul h⁻¹
    refine this.congr_deriv ?_
    rw [mul_one, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => l t) ((by fun_prop : Continuous fun t : ℝ => g' (q + (h * t) • e)).intervalIntegrable _ _)
  rw [mean, this, mul_one, mul_zero, zero_smul, add_zero, smul_sub]

/-- A quotient of differences has two slopes if the state has. -/
theorem quotient (t : Twice φ φ₁ φ₂) (c : ℝ) (v : Fin (n + 1) → ℝ) : Twice (fun q => c • (φ (q + v) - φ q)) (fun i q => c • (φ₁ i (q + v) - φ₁ i q)) fun i j q => c • (φ₂ i j (q + v) - φ₂ i j q) := by
  have := t.cont
  have := t.cont₁
  have := t.cont₂
  refine ⟨by fun_prop, fun i => by fun_prop, fun i j => ?_, fun i q => ?_, fun i j q => ?_⟩
  · have := t.cont₂ i j
    fun_prop
  · simpa only [add_right_comm] using ((t.slope i (q + v)).sub (t.slope i q)).const_smul c
  · simpa only [add_right_comm] using ((t.slope₁ i j (q + v)).sub (t.slope₁ i j q)).const_smul c

/-- The equation for a quotient of differences. The change of the potential is its source. -/
theorem quotient_holds {c : ℝ} {v q : Fin (n + 1) → ℝ} (h : Holds κ B φ φ₂ 0 q) (h' : Holds κ B φ φ₂ 0 (q + v)) :
    Holds κ B (fun q => c • (φ (q + v) - φ q)) (fun i j q => c • (φ₂ i j (q + v) - φ₂ i j q)) (c • (B (q + v) - B q) (φ (q + v))) q := by
  unfold Holds at *
  have e := congrArg (fun z => c • z) (congrArg₂ (· - ·) h' h)
  simp only [add_zero] at e
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, map_smul, map_sub, ContinuousLinearMap.sub_apply]
  rw [show c • ((B (q + v)) (φ (q + v)) - (B q) (φ q)) = c • ((B q) (φ (q + v)) - (B q) (φ q)) + c • ((B (q + v)) (φ (q + v)) - (B q) (φ (q + v))) by module] at e
  rw [← e]
  module

/-- The size does not change along the field. -/
theorem same_size (q : Fin (n + 1) → ℝ) (x : Fin n) (h : ℝ) : (q + h • along x.succ) 0 = q 0 := by simp [along, (Fin.succ_ne_zero x).symm]

/-- A state that is zero outside a ball, moved by at most one, is zero outside the next ball. -/
theorem moved {r : ℝ} {f : Fin n → ℝ} {x : Fin n} {h : ℝ} (h1 : |h| ≤ 1) (hf : f ∉ Metric.closedBall 0 (r + 1)) : f + h • along x ∉ Metric.closedBall 0 r := fun hh => hf (by
  rw [mem_closedBall_zero_iff] at *
  have e : ‖h • (along x : Fin n → ℝ)‖ ≤ 1 := by
    rw [norm_smul, along, Pi.norm_single, norm_one, mul_one]; exact h1
  calc ‖f‖ = ‖(f + h • along x) - h • along x‖ := by rw [add_sub_cancel_right]
    _ ≤ r + 1 := (norm_sub_le _ _).trans (add_le_add hh e))

/-- The weight of the state at a size is at most its energy. -/
theorem weight_le (F : Firm α β m C B B₀) (κ : ℝ) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) {q : Fin (n + 1) → ℝ} (hq : q 0 ∈ Icc α β) : ‖φ q‖ ^ 2 ≤ m⁻¹ * dens κ B φ φ₁ q := by
  have p1 := F.pos q hq (φ q)
  have p2 : 0 ≤ κ ^ 2 * ∑ i, ‖φ₁ i q‖ ^ 2 := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← div_eq_inv_mul, le_div_iff₀ F.low]
  unfold dens
  linarith

/-- **The energy of the slopes along the field, from one size to another.** The bound does not depend on `κ`. -/
theorem slopes [CompleteSpace W] (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {r M : ℝ} (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) (out : ∀ a ∈ Icc α β, ∀ f ∉ Metric.closedBall (0 : Fin n → ℝ) r, φ (join a f) = 0 ∧ ∀ i, φ₁ i (join a f) = 0)
    (x : Fin n) (lip : ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1), ∀ h : ℝ, |h| ≤ 1 → ‖B (join a f + h • along x.succ) - B (join a f)‖ ≤ M * |h|) {a₀ a : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) :
    ∫ f in Metric.closedBall 0 (r + 1), dens κ B (fun q => κ • φ₁ x.succ q) (fun i q => κ • φ₂ i x.succ q) (join a f) ≤ Real.exp ((C + 1) * (β - α)) * ((∫ f in Metric.closedBall 0 (r + 1), dens κ B (fun q => κ • φ₁ x.succ q) (fun i q => κ • φ₂ i x.succ q) (join a₀ f))
      + M ^ 2 * (m⁻¹ * (Real.exp ((C + 1) * (β - α)) * ∫ f in Metric.closedBall 0 (r + 1), dens κ B φ φ₁ (join a₀ f)))) := by
  set k := Metric.closedBall (0 : Fin n → ℝ) (r + 1) with hk
  have kc : IsCompact k := isCompact_closedBall _ _
  have big : ∀ f ∉ k, f ∉ Metric.closedBall (0 : Fin n → ℝ) r := fun f hf hr => hf (Metric.closedBall_subset_closedBall (by linarith) hr)
  have cφ := t.cont
  have cB := F.cont
  have I : ∀ {g : (Fin n → ℝ) → ℝ}, Continuous g → IntegrableOn g k := fun cg => cg.continuousOn.integrableOn_compact kc
  have cE : ∀ b, Continuous fun f => dens κ B φ φ₁ (join b f) := fun b => (dens_cont cB cφ t.cont₁).comp (by fun_prop)
  have E0 : 0 ≤ ∫ f in k, dens κ B φ φ₁ (join a₀ f) := integral_nonneg fun f => dens_low F φ φ₁ h₀
  have EE : ∀ b ∈ Icc α β, ∫ f in k, dens κ B φ φ₁ (join b f) ≤ Real.exp ((C + 1) * (β - α)) * ∫ f in k, dens κ B φ φ₁ (join a₀ f) := fun b hb => by
    simpa using plain F κ0 t (S := fun _ => 0) continuous_const kc h (fun a ha f hf => (out a ha f (big f hf)).2 0) le_rfl (by simp) h₀ hb
  have low := F.low
  have step : ∀ h' : ℝ, 0 < h' → h' ≤ 1 → ∀ b : ℝ, (∫ f in k, dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join b f)) =
      ∫ f in k, dens κ B (fun q => (κ * h'⁻¹) • (φ (q + h' • along x.succ) - φ q)) (fun i q => (κ * h'⁻¹) • (φ₁ i (q + h' • along x.succ) - φ₁ i q)) (join b f) := fun h' p _ b => by
    have e1 := fun q => mean_is (t.cont₁ x.succ) (t.slope x.succ) p.ne' q
    have e2 := fun i q => mean_is (t.cont₂ i x.succ) (t.slope₁ i x.succ) p.ne' q
    simp only [e1, e2, smul_smul]
  have main : ∀ h' : ℝ, 0 < h' → h' ≤ 1 → (∫ f in k, dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join a f)) ≤
      Real.exp ((C + 1) * (β - α)) * ((∫ f in k, dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join a₀ f)) + M ^ 2 * (m⁻¹ * (Real.exp ((C + 1) * (β - α)) * ∫ f in k, dens κ B φ φ₁ (join a₀ f)))) := fun h' p l => by
    have ab : |h'| ≤ 1 := by rwa [abs_of_pos p]
    rw [step h' p l a, step h' p l a₀]
    refine plain F κ0 (quotient t (κ * h'⁻¹) (h' • along x.succ)) (S := fun q => (κ * h'⁻¹) • (B (q + h' • along x.succ) - B q) (φ (q + h' • along x.succ))) (by fun_prop) kc (fun q hq => quotient_holds (h q hq) (h _ (by rwa [same_size])))
      (fun b hb f hf => ?_) (by positivity) (fun b hb => ?_) h₀ ha
    · rw [join_place, (out b hb f (big f hf)).2 0, (out b hb _ (moved ab hf)).2 0, sub_self, smul_zero]
    · have shift : ∫ f in k, ‖φ (join b (f + h' • along x))‖ ^ 2 ≤ ∫ f in k, ‖φ (join b f)‖ ^ 2 := by
        have z : ∀ f ∉ k, ‖φ (join b f)‖ ^ 2 = 0 := fun f hf => by rw [(out b hb f (big f hf)).1, norm_zero, zero_pow two_ne_zero]
        have z' : ∀ f ∉ k, ‖φ (join b (f + h' • along x))‖ ^ 2 = 0 := fun f hf => by rw [(out b hb _ (moved ab hf)).1, norm_zero, zero_pow two_ne_zero]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero z, setIntegral_eq_integral_of_forall_compl_eq_zero z', integral_add_right_eq_self (fun f => ‖φ (join b f)‖ ^ 2)]
      have pt : ∀ f ∈ k, ‖(κ * h'⁻¹) • (B (join b f + h' • along x.succ) - B (join b f)) (φ (join b f + h' • along x.succ))‖ ^ 2 ≤ κ ^ 2 * M ^ 2 * ‖φ (join b (f + h' • along x))‖ ^ 2 := fun f hf => by
        have l1 := lip b hb f hf h' ab
        rw [abs_of_pos p] at l1
        have l2 := ((B (join b f + h' • along x.succ) - B (join b f)).le_opNorm (φ (join b f + h' • along x.succ))).trans (mul_le_mul_of_nonneg_right l1 (norm_nonneg _))
        rw [← join_place, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < κ * h'⁻¹), ← mul_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left l2 (by positivity)).trans_eq ?_) 2
        field_simp
      have s1 := setIntegral_mono_on (I (by fun_prop)) (I (by fun_prop)) kc.measurableSet pt
      rw [integral_const_mul] at s1
      have s2 : ∫ f in k, ‖φ (join b f)‖ ^ 2 ≤ m⁻¹ * ∫ f in k, dens κ B φ φ₁ (join b f) := by
        rw [← integral_const_mul]
        exact integral_mono (I (by fun_prop)) ((I (cE b)).const_mul _) fun f => weight_le F κ φ₁ (q := join b f) hb
      calc κ⁻¹ ^ 2 * _ ≤ κ⁻¹ ^ 2 * (κ ^ 2 * M ^ 2 * ∫ f in k, ‖φ (join b (f + h' • along x))‖ ^ 2) := mul_le_mul_of_nonneg_left s1 (by positivity)
        _ = M ^ 2 * ∫ f in k, ‖φ (join b (f + h' • along x))‖ ^ 2 := by field_simp
        _ ≤ M ^ 2 * (m⁻¹ * (Real.exp ((C + 1) * (β - α)) * ∫ f in k, dens κ B φ φ₁ (join a₀ f))) := mul_le_mul_of_nonneg_left ((shift.trans s2).trans (mul_le_mul_of_nonneg_left (EE b hb) (by positivity))) (sq_nonneg _)
  have cont : ∀ b : ℝ, Continuous fun h' : ℝ => ∫ f in k, dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join b f) := fun b => by
    refine continuous_parametric_integral_of_continuous (f := fun h' f => dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join b f)) ?_ kc
    have j : Continuous fun p : ℝ × (Fin n → ℝ) => (p.1, join b p.2) := by fun_prop
    have j2 : Continuous fun p : ℝ × (Fin n → ℝ) => join b p.2 := by fun_prop
    have m1 := (mean_cont (e := along x.succ) (t.cont₁ x.succ)).comp j
    have m2 := fun i => (mean_cont (e := along x.succ) (t.cont₂ i x.succ)).comp j
    exact (continuous_const.mul (continuous_finset_sum _ fun i _ => (((m2 i).const_smul κ).norm.pow 2))).add ((m1.const_smul κ).inner ((cB.comp j2).clm_apply (m1.const_smul κ)))
  have lim := fun b => ((cont b).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mean_zero] at lim
  refine le_of_tendsto_of_tendsto (lim a) (((lim a₀).add_const _).const_mul _) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with h' hh
  exact main h' hh.1 hh.2
end

#print axioms plain
#print axioms mean_cont
#print axioms mean_zero
#print axioms mean_is
#print axioms quotient
#print axioms quotient_holds
#print axioms same_size
#print axioms moved
#print axioms weight_le
#print axioms slopes
end Fieldslopes
