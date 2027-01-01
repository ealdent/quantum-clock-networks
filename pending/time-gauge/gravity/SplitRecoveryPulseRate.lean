import SplitRecoveryPulseRay

/-! # A fixed pair of polynomial tests detects any nonzero candidate ray -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ} {e : ℕ → ℝ}

theorem Moments.rate_limit (h : Moments A V) (hJ : Realizes J) (h₁ : Centered A)
    (u : Poly β κ) (v : H) :
    Tendsto (fun j => rate (J u) (J (A j u)) (J ((A j * A j) u)) v)
      atTop (𝓝 (V * ‖⟪J u,v⟫_ℂ‖^2)) := by
  have hf := h.moving_first hJ h₁ (tendsto_const_nhds (x:=v)) u
  have hg := h.moving_square hJ (tendsto_const_nhds (x:=v)) u
  have ht := (Complex.continuous_re.tendsto _).comp
    ((((Complex.continuous_conj.tendsto _).comp hg).const_mul ⟪J u,v⟫_ℂ).sub
      (hf.mul ((Complex.continuous_conj.tendsto _).comp hf)))
  rw [map_mul,Complex.conj_ofReal,zero_mul,sub_zero,mul_left_comm,Complex.mul_conj,
    Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at ht
  exact ht

theorem Moments.rate_witness (h : Moments A V) (hJ : Realizes J) (h₁ : Centered A)
    {v : H} (hv : ‖v‖ = 1) :
    ∃ (u : Poly β κ) (M m : ℝ), 0 < m ∧ ‖J u‖ ≤ M ∧ ∀ᶠ j in atTop,
      ‖J (A j u)‖ ≤ M ∧ ‖J ((A j * A j) u)‖ ≤ M ∧
      m ≤ rate (J u) (J (A j u)) (J ((A j * A j) u)) v := by
  obtain ⟨u,hu⟩ := witness hJ.dense h.positive (le_refl 0)
    (show 0 < Real.sqrt V * ‖v‖ from mul_pos (Real.sqrt_pos.mpr h.positive)
      (hv.symm ▸ zero_lt_one))
  rw [mul_zero,norm_pos_iff] at hu
  have hvu := norm_pos_iff.mpr (right_ne_zero_of_mul hu)
  have hp := mul_pos h.positive (pow_pos hvu 2)
  obtain ⟨C,hC⟩ := (h.first_norm hJ u).isBoundedUnder_le.eventually_le
  obtain ⟨D,hD⟩ := h.square_bounded hJ u
  refine ⟨u,max ‖J u‖ (max C D),_,half_pos hp,le_max_left _ _,?_⟩
  filter_upwards [hC,hD,(h.rate_limit hJ h₁ u v).eventually_const_lt (half_lt_self hp)]
    with j hj hk hl
  exact ⟨hj.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hk.trans ((le_max_right _ _).trans (le_max_right _ _)),hl.le⟩

variable {v : H} {a b M m : ℝ}

/-- An exact finite-interval estimate with an explicit endpoint error. -/
theorem Pulse.interval_loss (hp : Pulse J A (fun j => e j) ψ) (hJ : Realizes J)
    {j : ℕ} (hs : 0 < s j) (hv : ‖v‖ = 1) (hx : ∀ t, ‖ψ j t‖ = 1)
    (u : Poly β κ) (hu : ‖J u‖ ≤ M) (hq : ‖J (rescale s A j u)‖ ≤ M)
    (hr : ‖J ((rescale s A j * rescale s A j) u)‖ ≤ M)
    (hm : 0 < m) (hm' : m ≤ rate (J u) (J (rescale s A j u))
      (J ((rescale s A j * rescale s A j) u)) v) (hab : a ≤ b) :
    s j * ((b-a) * (m^2 / 2)) ≤
      2*m*M^2 + s j * ((m^2 + 8*M^4) * ∫ t in a..b, loss v (ψ j t)) := by
  let q := J (rescale s A j u)
  let r := J ((rescale s A j * rescale s A j) u)
  have hR : IntervalIntegrable (fun t => m * rate (J u) q r (ψ j t)) volume a b :=
    (((rate_continuous _ _ _).comp (hp.continuous j)).intervalIntegrable _ _).const_mul m
  have hL : IntervalIntegrable (fun t => (m^2 + 8*M^4) * loss v (ψ j t)) volume a b :=
    (((loss_continuous _).comp (hp.continuous j)).intervalIntegrable _ _).const_mul _
  have hI := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c:=m^2/2)) (hR.add hL)
    (fun t _ => rate_loss hu hq hr hv (hx t) hm hm')
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add hR hL,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hI
  have hB (t : ℝ) := abs_le.mp (current_bound hu hq (hx t).le)
  have hF : s j * (∫ t in a..b, rate (J u) q r (ψ j t)) ≤ 2*M^2 := by
    rw [show s j * (∫ t in a..b, rate (J u) q r (ψ j t)) =
      _ from hp.current_integral hJ hs u a b]
    linarith [(hB b).2,(hB a).1]
  refine (mul_le_mul_of_nonneg_left hI hs.le).trans ?_
  rw [mul_add,mul_left_comm (s j) m,show 2*m*M^2 = m*(2*M^2) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left hF hm.le) le_rfl

#print axioms Moments.rate_limit
#print axioms Moments.rate_witness
#print axioms Pulse.interval_loss
end ADM.SplitWick.Recovery
