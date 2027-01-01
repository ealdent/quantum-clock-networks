import GowdyRenormPhysical

/-! # Integrating the actual oscillator coefficients over two positive areas -/
noncomputable section
namespace ADM.Gowdy.Renorm
open MeasureTheory Set
open UV (Step scaled)
open scoped Interval
set_option maxHeartbeats 820000

variable {k s t a b : ℝ}

theorem on_positive {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : ∀ u : ℝ, 0 < u → ContinuousAt f u) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable (fun u hu => (h u ((lt_min ha hb).trans_le hu.1)).continuousWithinAt)

theorem raw_continuous (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => (raw k s u).xx) t ∧
    ContinuousAt (fun u => (raw k s u).sym) t ∧
    ContinuousAt (fun u => (raw k s u).pp) t := by
  have h₁ : ContinuousAt (fun u => (scaled k s u).a) t :=
    (UV.y_deriv (UV.launch k s 1 0) ht).continuousAt
  have h₂ : ContinuousAt (fun u => (scaled k s u).b) t :=
    (UV.y_deriv (UV.launch k s 0 1) ht).continuousAt
  have h₃ : ContinuousAt (fun u => (scaled k s u).c) t :=
    (UV.v_deriv (UV.launch k s 1 0) hk ht).continuousAt
  have h₄ : ContinuousAt (fun u => (scaled k s u).d) t :=
    (UV.v_deriv (UV.launch k s 0 1) hk ht).continuousAt
  have h₅ : ContinuousAt (fun u : ℝ => 2*k*u) t := continuousAt_const.mul continuousAt_id
  have h₆ : 2*k*t ≠ 0 := by positivity
  have hx := h₃.sub (h₁.div h₅ h₆)
  have hy := h₄.sub (h₂.div h₅ h₆)
  exact ⟨continuousAt_const.mul ((hx.pow 2).add (h₁.pow 2)),
    continuousAt_const.mul ((hx.mul hy).add (h₁.mul h₂)),
    continuousAt_const.mul ((hy.pow 2).add (h₂.pow 2))⟩

theorem mean_continuous (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => (raw k s u).mean) t :=
  ((raw_continuous hk s ht).1.add (raw_continuous hk s ht).2.2).div_const 2

theorem pair_continuous (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    ContinuousAt (fun u => (raw k s u).pair) t := by
  obtain ⟨hx,hy,hz⟩ := raw_continuous hk s ht
  simp only [Form.pair,Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.continuousAt.comp ((hx.sub hz).div_const 2)).add
    ((Complex.continuous_ofReal.continuousAt.comp hy).mul continuousAt_const)

theorem raw_integrable (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u => (raw k s u).xx) volume a b ∧
    IntervalIntegrable (fun u => (raw k s u).sym) volume a b ∧
    IntervalIntegrable (fun u => (raw k s u).pp) volume a b :=
  ⟨on_positive (fun _ ht => (raw_continuous hk s ht).1) ha hb,
    on_positive (fun _ ht => (raw_continuous hk s ht).2.1) ha hb,
    on_positive (fun _ ht => (raw_continuous hk s ht).2.2) ha hb⟩

theorem mean_integrable (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => (raw k s t).mean) volume a b :=
  on_positive (fun _ ht => mean_continuous hk s ht) ha hb

theorem pair_integrable (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => (raw k s t).pair) volume a b :=
  on_positive (fun _ ht => pair_continuous hk s ht) ha hb

theorem counter_continuous (hk : 0 < k) (ht : 0 < t) :
    ContinuousAt (counter k) t := by
  unfold counter
  fun_prop (disch := positivity)

theorem counter_integrable (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (counter k) volume a b :=
  on_positive (fun _ ht => counter_continuous hk ht) ha hb

theorem integrated_mean (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (integrated k s a b).mean = ∫ t in a..b, (raw k s t).mean := by
  obtain ⟨hx,_,hz⟩ := raw_integrable hk s ha hb
  simp only [integrated,Form.integral,Form.mean,intervalIntegral.integral_div,
    intervalIntegral.integral_add hx hz]

theorem integrated_pair (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (integrated k s a b).pair = ∫ t in a..b, (raw k s t).pair := by
  obtain ⟨hx,_,hz⟩ := raw_integrable hk s ha hb
  have h := pair_integrable hk s ha hb
  apply Complex.ext
  · refine Eq.trans ?_ (Complex.reCLM.intervalIntegral_comp_comm h)
    simp only [integrated,Form.integral,Form.pair,Complex.reCLM_apply,
      intervalIntegral.integral_div,intervalIntegral.integral_sub hx hz]
  · exact Complex.imCLM.intervalIntegral_comp_comm h

theorem integrated_eval (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) (Q P : ℝ) :
    (integrated k s a b).eval Q P = ∫ t in a..b, (raw k s t).eval Q P := by
  obtain ⟨hx,hy,hz⟩ := raw_integrable hk s ha hb
  have hu := ((hy.const_mul 2).mul_const Q).mul_const P
  simp only [integrated,Form.integral,Form.eval]
  rw [intervalIntegral.integral_add ((hx.mul_const _).add hu) (hz.mul_const _),
    intervalIntegral.integral_add (hx.mul_const _) hu]
  simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]

theorem integrated_launch (hk : 0 < k) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (Q P : ℝ) :
    (integrated k s a b).eval Q P =
      ∫ t in a..b, physicalEnergy (UV.launch k s (Q/√k) (P/√k)) t := by
  rw [integrated_eval hk s ha hb]
  exact intervalIntegral.integral_congr
    (fun _ hu => raw_launch hk hs ((lt_min ha hb).trans_le hu.1) Q P)

theorem integratedCounter_eq (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    integratedCounter k a b = (b-a)*k/2 + (1/a-1/b)/16/k := by
  let f := fun t : ℝ => k/2*t - 1/(16*k*t)
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (counter k t) t := by
    convert ((hasDerivAt_id' t).const_mul (k/2)).sub
      ((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).const_mul (16*k))
        (by dsimp; positivity)) using 1
    unfold counter
    field_simp
    ring
  rw [integratedCounter,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hu => hf _ ((lt_min ha hb).trans_le hu.1)) (counter_integrable hk ha hb)]
  unfold f
  field_simp
  ring

#print axioms on_positive
#print axioms raw_continuous
#print axioms mean_continuous
#print axioms pair_continuous
#print axioms raw_integrable
#print axioms mean_integrable
#print axioms pair_integrable
#print axioms counter_continuous
#print axioms counter_integrable
#print axioms integrated_mean
#print axioms integrated_pair
#print axioms integrated_eval
#print axioms integrated_launch
#print axioms integratedCounter_eq
end ADM.Gowdy.Renorm
