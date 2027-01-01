import ClockFlow.Isolate

/-! Exponentially small moments force actual vanishing on the outer
interval. No analytic continuation or fixed sign is assumed. -/
noncomputable section
namespace ClockFlow.Support
open Filter Topology MeasureTheory
variable {f Q : ℝ → ℝ} {p q A c r : ℝ}

theorem eliminate (hf : Continuous f) (hQ : Continuous Q) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (top : Q p = 1) (range : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≠ 0 → 0 ≤ Q x)
    (uniq : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ p → Q x < 1)
    (hq : 0 ≤ q) (lt : q < 1)
    (h : ∀ k : ℕ, (∫ x in (0:ℝ)..1, Q x^k * f x) ≤ A*q^k) : f p ≤ 0 := by
  by_contra! v
  obtain ⟨c,hc,clt,sign⟩ := avoid hf hQ v uniq
  obtain ⟨β,b,b1⟩ := exists_between (max_lt clt lt)
  obtain ⟨cb,qb⟩ := max_lt_iff.mp b
  have b0 := hc.trans_lt cb
  let u := ∫ x in (0:ℝ)..1, bump f Q β x
  let w := ∫ x in (0:ℝ)..1, |f x|
  have u0 : 0 < u := by
    apply intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by unfold bump; fun_prop))
    · intro x _
      exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    refine ⟨p,hp,?_⟩
    rw [bump,top]
    exact mul_pos (lt_max_of_lt_left (sub_pos.mpr b1)) (abs_pos.mpr v.ne')
  have band (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (ne : f x ≠ 0) :
      0 ≤ Q x ∧ Q x ≤ 1 := by
    refine ⟨range x hx ne,?_⟩
    by_cases e : x = p
    · exact (e ▸ top).le
    exact (uniq _ hx e).le
  have bound (k : ℕ) : u ≤ A*(q/β)^k + (c/β)^k*w := by
    have a := (lower hf hQ hc cb.le band sign k).trans (add_le_add (h k) le_rfl)
    rw [div_pow,div_pow,← mul_div_assoc,div_mul_eq_mul_div,← add_div,
      le_div_iff₀ (pow_pos b0 _),mul_comm]
    exact a
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq b0.le)
    ((div_lt_one b0).mpr qb)).const_mul A
  have t' := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc b0.le)
    ((div_lt_one b0).mpr cb)).mul_const w
  have limit := t.add t'
  rw [mul_zero,zero_mul,add_zero] at limit
  exact u0.not_ge (ge_of_tendsto limit (Eventually.of_forall bound))

theorem Moments.vanish (h : Moments f A r) (hf : Continuous f) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (e : r < x) : f x = 0 := by
  by_contra ne
  obtain ⟨n,p,n0,hp,fp,pr,lt,nn⟩ := choose_peak f hr hx e ne
  have pos := hr.trans pr
  let Q := fun y : ℝ => peak n (y/p)
  let g := fun y : ℝ => f p * f y
  have unique (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) (d : y ≠ p) : Q y < 1 := by
    have t : 1-y/p ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun z => d (by
      simpa using (div_eq_iff pos.ne').mp z)))
    cases n with
    | zero => omega
    | succ n => exact (summit n (div_nonneg hy.1 pos.le)).trans_lt (sub_lt_self _ (sq_pos_of_ne_zero t))
  have k (i : ℕ) : (∫ y in (0:ℝ)..1, Q y^i*g y) ≤ |f p| * A * price n (r/p)^i := by
    have q := (h.scale (f p)).peaks (continuous_const.mul hf) hr pr n i 0
    simp only [weighted,pow_zero,one_mul,mul_one] at q
    exact (le_abs_self _).trans q
  have z : g p ≤ 0 := eliminate (continuous_const.mul hf) (by unfold peak; fun_prop) hp
    (by simp [peak,div_self pos.ne']) (fun y hy a => nn y hy (right_ne_zero_of_mul a))
    unique (by unfold price; positivity) lt k
  exact (mul_self_pos.mpr fp).not_ge z

end ClockFlow.Support
