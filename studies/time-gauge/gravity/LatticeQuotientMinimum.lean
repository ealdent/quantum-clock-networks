import LatticeQuotientBest

/-!
Comparison for a family of squared distances indexed by translations.
At each time the differential estimate is needed only for frozen angles
which minimize the distance at that time.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

private theorem right_deriv_nonneg {f : ℝ → ℝ} {x v : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt f v x)
    (hm : ∀ y ∈ Icc (0:ℝ) 1, f x ≤ f y) : 0 ≤ v := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hm y ⟨hx.1.trans hy.1.le,hy.2.le⟩)) (sub_nonneg.mpr hy.1.le)

/-- The endpoint has a nearest translate, and its weighted gap cannot
exceed the initial gap at *any* prescribed angle. Minimize jointly in
time and angle, with a strict linear tilt to force the terminal time. -/
theorem minimum_comparison (F : ℝ → Point → ℝ) (K : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ∀ a : Point,
      ContinuousAt (fun p : ℝ × Point => F p.1 p.2) (t,a))
    (hp : ∀ a : Point, ∃ b ∈ angleBox, ∀ t, F t b = F t a)
    (hv : ∀ t ∈ Ico (0:ℝ) 1, ∀ a : Point, (∀ b, F t a ≤ F t b) →
      ∃ v : ℝ, HasDerivAt (fun r => F r a) v t ∧ v ≤ K * F t a) :
    ∃ a : Point, (∀ b, F 1 a ≤ F 1 b) ∧ ∀ b, Real.exp (-K) * F 1 a ≤ F 0 b := by
  have h1 : Continuous (F 1) := continuous_iff_continuousAt.mpr fun a =>
    (hf 1 ⟨zero_le_one,le_rfl⟩ a).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨a,_,ha⟩ := angleBox_compact.exists_isMinOn angleBox_nonempty h1.continuousOn
  have hmin (b : Point) : F 1 a ≤ F 1 b := by
    obtain ⟨d,hd,he⟩ := hp b
    rw [← he]
    exact isMinOn_iff.mp ha d hd
  refine ⟨a,hmin,?_⟩
  intro b
  by_contra! hbad
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hbad)
  let W (t : ℝ) (v : Point) := Real.exp (-K*t) * F t v - ε*t
  let A := Icc (0:ℝ) 1 ×ˢ angleBox
  have hc : ContinuousOn (fun p : ℝ × Point => W p.1 p.2) A := by
    rintro ⟨t,v⟩ ht
    apply ContinuousAt.continuousWithinAt
    unfold W
    exact (ContinuousAt.mul (by fun_prop) (hf t ht.1 v)).sub (by fun_prop)
  have hn : A.Nonempty := (nonempty_Icc.mpr zero_le_one).prod angleBox_nonempty
  obtain ⟨⟨t,v⟩,ht,hw⟩ := (isCompact_Icc.prod angleBox_compact).exists_isMinOn hn hc
  have hb (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (d : Point) : W t v ≤ W r d := by
    obtain ⟨d',hd',he⟩ := hp d
    have hu : W t v ≤ W r d' := isMinOn_iff.mp hw (r,d') ⟨hr,hd'⟩
    simpa only [W,he] using hu
  have ht' : t ∈ Icc (0:ℝ) 1 := ht.1
  rcases ht'.2.eq_or_lt with ht1|ht1
  · subst t
    have hu := hb 0 ⟨le_rfl,zero_le_one⟩ b
    simp only [W,mul_one,mul_zero,Real.exp_zero,one_mul,sub_zero] at hu
    linarith [mul_le_mul_of_nonneg_left (hmin v) (Real.exp_pos (-K)).le]
  have hopt (d : Point) : F t v ≤ F t d := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (-K*t))).mp
    exact (sub_le_sub_iff_right (ε*t)).mp (hb t ht' d)
  obtain ⟨z,hz,hz'⟩ := hv t ⟨ht'.1,ht1⟩ v hopt
  have he := (((hasDerivAt_id' t).const_mul (-K)).exp.mul hz).sub
    ((hasDerivAt_id' t).const_mul ε)
  have hpos := right_deriv_nonneg ⟨ht'.1,ht1⟩ he (fun r hr => hb r hr v)
  simp only [mul_one] at hpos
  linarith [mul_le_mul_of_nonneg_left hz' (Real.exp_pos (-K*t)).le]

#print axioms minimum_comparison
end ADM.Quantum.LatticeChart
