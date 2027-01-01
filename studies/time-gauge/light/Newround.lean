import Norepeat

/- **In two classical waves the matter does not repeat from round to round.** A slow wave has the frequency `f₀`, a fast wave the frequency `q f₀`. The matter has finitely many levels, the energy `h`, and it feels both waves by the quantity `d`. Let no state be left alone both by `h` and by `d`, and let the slow wave have a strength between two fixed bounds. **Then the state of the matter after `r` rounds of the fast wave differs from the state before, for every `r` with `0 < r < q`, by at least a fixed amount on the average** (`new_round`). The amount does not depend on the solution. The reason is `Norepeat.no_repeat`: the slow wave has changed in between. -/
namespace Newround
open MeasureTheory Filter Topology ContinuousLinearMap
open Bodycourse Drifting Onedipole Norepeat

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Two classical waves, a slow one and a fast one. -/
noncomputable def two (f₀ : ℝ) (q : ℕ) (p : ℝ × ℝ × ℝ) (t : ℝ) : ℝ := p.1 * Real.cos (f₀ * t) + p.2.1 * Real.cos (q * f₀ * t + p.2.2)

theorem two_cont (f₀ : ℝ) (q : ℕ) (p : ℝ × ℝ × ℝ) : Continuous (two f₀ q p) := by unfold two; fun_prop

theorem two_near (f₀ : ℝ) (q : ℕ) (p p' : ℝ × ℝ × ℝ) (t : ℝ) : |two f₀ q p t - two f₀ q p' t| ≤ |p.1 - p'.1| + |p.2.1 - p'.2.1| + |p'.2.1| * |p.2.2 - p'.2.2| := by
  have e : two f₀ q p t - two f₀ q p' t = (p.1 - p'.1) * Real.cos (f₀ * t) + (p.2.1 - p'.2.1) * Real.cos (q * f₀ * t + p.2.2) + p'.2.1 * (Real.cos (q * f₀ * t + p.2.2) - Real.cos (q * f₀ * t + p'.2.2)) := by unfold two; ring
  have c : |Real.cos (q * f₀ * t + p.2.2) - Real.cos (q * f₀ * t + p'.2.2)| ≤ |p.2.2 - p'.2.2| := by
    have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt) (fun x _ => by rw [norm_neg, Real.norm_eq_abs]; exact Real.abs_sin_le_one x) (Set.mem_univ (q * f₀ * t + p'.2.2)) (Set.mem_univ (q * f₀ * t + p.2.2))
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at k
    refine k.trans (le_of_eq ?_)
    congr 1
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left c (abs_nonneg _)

variable [CompleteSpace W]

/-- After `r` rounds of the fast wave the slow wave is another one. -/
theorem slow_changed {f₀ : ℝ} (f0 : 0 < f₀) {q r : ℕ} (r0 : 0 < r) (rq : r < q) {p : ℝ × ℝ × ℝ} (p0 : p.1 ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo 0 ((1 - (r : ℝ) / q) * (Real.pi / f₀))) : two f₀ q p (t + r * (2 * Real.pi / (q * f₀))) ≠ two f₀ q p t := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast r0.trans rq
  have rr : (0 : ℝ) < r := by exact_mod_cast r0
  have rq' : (r : ℝ) / q < 1 := (div_lt_one q0).mpr (by exact_mod_cast rq)
  have rq0 : 0 < (r : ℝ) / q := by positivity
  have pi := Real.pi_pos
  have fast : Real.cos (q * f₀ * (t + r * (2 * Real.pi / (q * f₀))) + p.2.2) = Real.cos (q * f₀ * t + p.2.2) := by
    rw [show q * f₀ * (t + r * (2 * Real.pi / (q * f₀))) + p.2.2 = q * f₀ * t + p.2.2 + r * (2 * Real.pi) by field_simp; ring]
    exact Real.cos_add_nat_mul_two_pi _ _
  have slow : Real.cos (f₀ * (t + r * (2 * Real.pi / (q * f₀)))) - Real.cos (f₀ * t) = -2 * Real.sin (f₀ * t + r / q * Real.pi) * Real.sin (r / q * Real.pi) := by
    rw [Real.cos_sub_cos]
    congr 2
    · congr 2
      field_simp
      ring
    · field_simp
      ring
  have s1 : 0 < Real.sin (r / q * Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have s2 : 0 < Real.sin (f₀ * t + r / q * Real.pi) := by
    have a : 0 < f₀ * t := mul_pos f0 ht.1
    have b : f₀ * t < (1 - r / q) * Real.pi := by
      have := mul_lt_mul_of_pos_left ht.2 f0
      rwa [show f₀ * ((1 - (r : ℝ) / q) * (Real.pi / f₀)) = (1 - r / q) * Real.pi by field_simp] at this
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have e : two f₀ q p (t + r * (2 * Real.pi / (q * f₀))) - two f₀ q p t = p.1 * (-2 * Real.sin (f₀ * t + r / q * Real.pi) * Real.sin (r / q * Real.pi)) := by
    rw [← slow, two, two, fast]
    ring
  intro same
  rw [same, sub_self] at e
  have : p.1 * (-2 * Real.sin (f₀ * t + r / q * Real.pi) * Real.sin (r / q * Real.pi)) ≠ 0 := mul_ne_zero p0 (by nlinarith [mul_pos s1 s2])
  exact this e.symm

/-- The waves that are allowed: the strength of the slow one lies between two fixed bounds. -/
def Allowed (a₀ G : ℝ) : Set (ℝ × ℝ × ℝ) := {p | a₀ ≤ |p.1| ∧ |p.1| ≤ G ∧ |p.2.1| ≤ G ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 2 * Real.pi}

theorem allowed_compact (a₀ G : ℝ) : IsCompact (Allowed a₀ G) := by
  have big : IsCompact (Set.Icc (-G) G ×ˢ Set.Icc (-G) G ×ˢ Set.Icc 0 (2 * Real.pi)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine big.of_isClosed_subset ?_ fun p hp => ⟨abs_le.mp hp.2.1, abs_le.mp hp.2.2.1, hp.2.2.2⟩
  have c1 : IsClosed {p : ℝ × ℝ × ℝ | a₀ ≤ |p.1|} := isClosed_le continuous_const (by fun_prop)
  have c2 : IsClosed {p : ℝ × ℝ × ℝ | |p.1| ≤ G} := isClosed_le (by fun_prop) continuous_const
  have c3 : IsClosed {p : ℝ × ℝ × ℝ | |p.2.1| ≤ G} := isClosed_le (by fun_prop) continuous_const
  have c4 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} := isClosed_le continuous_const (by fun_prop)
  have c5 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ 2 * Real.pi} := isClosed_le (by fun_prop) continuous_const
  exact c1.inter (c2.inter (c3.inter (c4.inter c5)))

/-- How much the matter differs after `r` rounds of the fast wave, added up over the time until the slow wave is back. -/
noncomputable def differs (f₀ : ℝ) (q r : ℕ) (ψ : ℝ → W) : ℝ := ∫ t in (0 : ℝ)..(1 - (r : ℝ) / q) * (2 * Real.pi / f₀), ‖own (ψ (t + r * (2 * Real.pi / (q * f₀)))) - own (ψ t)‖

/-- **Each round of the fast wave finds the matter in other states**, for one number `r` of rounds. -/
theorem one_round [FiniteDimensional ℂ W] {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) {f₀ a₀ G : ℝ} (f0 : 0 < f₀) (a0 : 0 < a₀) {q r : ℕ} (r0 : 0 < r) (rq : r < q) :
    ∃ y : ℝ, 0 < y ∧ ∀ p ∈ Allowed a₀ G, ∀ ψ : ℝ → W, Runs h d (two f₀ q p) ψ → (∀ t, ‖ψ t‖ = ‖ψ 0‖) → y * ‖ψ 0‖ ^ 2 ≤ differs f₀ q r ψ := by
  haveI : ProperSpace W := FiniteDimensional.proper ℂ W
  have q0 : (0 : ℝ) < q := by exact_mod_cast r0.trans rq
  have rr : (0 : ℝ) < r := by exact_mod_cast r0
  have rq' : (r : ℝ) / q < 1 := (div_lt_one q0).mpr (by exact_mod_cast rq)
  have pi := Real.pi_pos
  set T := (1 - (r : ℝ) / q) * (2 * Real.pi / f₀) with hT
  set s := r * (2 * Real.pi / (q * f₀)) with hs
  have s0 : 0 < s := by positivity
  have T0 : 0 < T := mul_pos (by linarith) (by positivity)
  by_contra none
  push_neg at none
  have bad : ∀ n : ℕ, ∃ (p : ℝ × ℝ × ℝ) (v : W) (ψ : ℝ → W), p ∈ Allowed a₀ G ∧ ‖v‖ = 1 ∧ ψ 0 = v ∧ Runs h d (two f₀ q p) ψ ∧ (∀ t, ‖ψ t‖ = 1) ∧ differs f₀ q r ψ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨p, hp, ψ, run, len, lt⟩ := none (1 / ((n : ℝ) + 1)) (by positivity)
    have n0 : ‖ψ 0‖ ≠ 0 := fun z => by
      have all : ∀ t, ψ t = 0 := fun t => norm_eq_zero.mp ((len t).trans z)
      rw [z] at lt
      simp [differs, all] at lt
    set k : ℂ := ((‖ψ 0‖⁻¹ : ℝ) : ℂ) with hk
    have nk : ‖k‖ = ‖ψ 0‖⁻¹ := by rw [hk, Complex.norm_real, norm_inv, norm_norm]
    have ow : ∀ t, own (k • ψ t) = ((‖ψ 0‖⁻¹ ^ 2 : ℝ) : ℂ) • own (ψ t) := fun t => by
      rw [own, step_smul_left, step_smul_right, smul_smul, hk, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two]
      rfl
    refine ⟨p, k • ψ 0, fun t => k • ψ t, hp, ?_, rfl, fun t => ?_, fun t => ?_, ?_⟩
    · rw [norm_smul, nk, inv_mul_cancel₀ n0]
    · refine ((run t).const_smul k).congr_deriv ?_
      rw [map_smul, map_smul]
      module
    · rw [norm_smul, nk, len t, inv_mul_cancel₀ n0]
    · have e : differs f₀ q r (fun t => k • ψ t) = ‖ψ 0‖⁻¹ ^ 2 * differs f₀ q r ψ := by
        unfold differs
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [ow]
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [e, inv_pow, inv_mul_lt_iff₀ (by positivity)]
      linarith
  choose p v ψ hp hv start run len lt using bad
  obtain ⟨⟨p', v'⟩, hpv, σ, mono, lim⟩ := ((allowed_compact a₀ G).prod (isCompact_sphere (0 : W) 1)).tendsto_subseq (x := fun n => (p n, v n)) fun n => ⟨hp n, by rw [mem_sphere_zero_iff_norm]; exact hv n⟩
  have hp' : p' ∈ Allowed a₀ G := hpv.1
  have hv' : ‖v'‖ = 1 := mem_sphere_zero_iff_norm.mp hpv.2
  obtain ⟨M, hM, M0, runs⟩ := law_there self sym (two_cont f₀ q p')
  have lp : Tendsto (fun n => p (σ n)) atTop (𝓝 p') := (continuous_fst.tendsto _).comp lim
  have lv : Tendsto (fun n => v (σ n)) atTop (𝓝 v') := (continuous_snd.tendsto _).comp lim
  set e : ℕ → ℝ := fun n => (T + s) * ((|(p (σ n)).1 - p'.1| + |(p (σ n)).2.1 - p'.2.1| + |p'.2.1| * |(p (σ n)).2.2 - p'.2.2|) * (‖d‖ * 1)) + ‖v (σ n) - v'‖ with he
  have le : Tendsto e atTop (𝓝 0) := by
    have g : Continuous fun x : (ℝ × ℝ × ℝ) × W => (T + s) * ((|x.1.1 - p'.1| + |x.1.2.1 - p'.2.1| + |p'.2.1| * |x.1.2.2 - p'.2.2|) * (‖d‖ * 1)) + ‖x.2 - v'‖ := by fun_prop
    have k := (g.tendsto (p', v')).comp (lp.prodMk_nhds lv)
    simpa [he, Function.comp_def] using k
  have close : ∀ n t, 0 ≤ t → t ≤ T + s → ‖ψ (σ n) t - M t v'‖ ≤ e n := fun n t t0 tT => by
    have k := courses_near (two_cont f₀ q (p (σ n))) (two_cont f₀ q p') hM (run (σ n)) (fun t => (len _ t).trans (len _ 0).symm) (two_near f₀ q (p (σ n)) p') v' t0 tT
    rwa [len, start] at k
  have on : ∀ n t, 0 ≤ t → t ≤ T + s → ‖own (ψ (σ n) t) - own (M t v')‖ ≤ 2 * e n := fun n t t0 tT => by
    have k := Lawmoves.own_near (ψ (σ n) t) (M t v')
    rw [len, LinearIsometryEquiv.norm_map, hv'] at k
    have := close n t t0 tT
    linarith
  have gc : ∀ φ : ℝ → W, Continuous φ → Continuous fun t => ‖own (φ (t + s)) - own (φ t)‖ := fun φ c => ((own_flows.comp (c.comp (by fun_prop))).sub (own_flows.comp c)).norm
  have zero : differs f₀ q r (fun t => M t v') ≤ 0 := by
    have b : ∀ n, differs f₀ q r (fun t => M t v') ≤ 1 / ((σ n : ℝ) + 1) + T * (4 * e n) := fun n => by
      have i1 := (gc _ (run (σ n)).cont).intervalIntegrable (μ := volume) 0 T
      have k := intervalIntegral.integral_mono_on T0.le ((gc _ (runs v').cont).intervalIntegrable (μ := volume) 0 T) (i1.add (intervalIntegrable_const (c := 4 * e n))) fun t ht => by
        have h1 := on n (t + s) (by linarith [ht.1]) (by linarith [ht.2])
        have h2 := on n t ht.1 (by linarith [ht.2])
        rw [norm_sub_rev] at h1
        have e1 : own (M (t + s) v') - own (M t v') = (own (M (t + s) v') - own (ψ (σ n) (t + s))) + (own (ψ (σ n) (t + s)) - own (ψ (σ n) t)) + (own (ψ (σ n) t) - own (M t v')) := by abel
        show ‖own (M (t + s) v') - own (M t v')‖ ≤ ‖own (ψ (σ n) (t + s)) - own (ψ (σ n) t)‖ + 4 * e n
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        have := norm_add_le (own (M (t + s) v') - own (ψ (σ n) (t + s))) (own (ψ (σ n) (t + s)) - own (ψ (σ n) t))
        linarith
      rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at k
      exact k.trans (add_le_add (lt (σ n)).le le_rfl)
    have l1 : Tendsto (fun n => 1 / ((σ n : ℝ) + 1) + T * (4 * e n)) atTop (𝓝 (0 + T * (4 * 0))) := (tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop).add ((le.const_mul 4).const_mul T)
    rw [mul_zero, mul_zero, add_zero] at l1
    exact ge_of_tendsto' l1 b
  have same : ∀ t ∈ Set.Ioo 0 ((1 - (r : ℝ) / q) * (Real.pi / f₀)), own (M (t + s) v') = own (M t v') := fun t ht => by
    by_contra ne
    have tT : t ≤ T := by
      refine ht.2.le.trans ?_
      rw [hT]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) f0.le) (by linarith)
    have k := intervalIntegral.integral_pos T0 (gc _ (runs v').cont).continuousOn (fun _ _ => norm_nonneg _) ⟨t, ⟨ht.1.le, tT⟩, norm_pos_iff.mpr (sub_ne_zero.mpr ne)⟩
    exact absurd zero (not_le.mpr k)
  have p0 : p'.1 ≠ 0 := fun z => by
    have := hp'.1
    rw [z, abs_zero] at this
    linarith
  refine no_repeat self sym apart (runs v') (fun t => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]) ?_ (by
    have : 0 < 1 - (r : ℝ) / q := by linarith
    positivity) (fun t ht => slow_changed f0 r0 rq p0 ht) same
  simp only [M0]
  intro z
  rw [z, norm_zero] at hv'
  exact zero_ne_one hv'

/-- **Each round of the fast wave finds the matter in other states.** One number `y` serves for all `r` with `0 < r < q`. -/
theorem new_round [FiniteDimensional ℂ W] {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) {f₀ a₀ : ℝ} (G : ℝ) (f0 : 0 < f₀) (a0 : 0 < a₀) (q : ℕ) :
    ∃ y : ℝ, 0 < y ∧ ∀ r, 0 < r → r < q → ∀ p ∈ Allowed a₀ G, ∀ ψ : ℝ → W, Runs h d (two f₀ q p) ψ → (∀ t, ‖ψ t‖ = ‖ψ 0‖) → y * ‖ψ 0‖ ^ 2 ≤ differs f₀ q r ψ := by
  have each : ∀ r : ℕ, ∃ y : ℝ, 0 < y ∧ (0 < r → r < q → ∀ p ∈ Allowed a₀ G, ∀ ψ : ℝ → W, Runs h d (two f₀ q p) ψ → (∀ t, ‖ψ t‖ = ‖ψ 0‖) → y * ‖ψ 0‖ ^ 2 ≤ differs f₀ q r ψ) := fun r => by
    by_cases c : 0 < r ∧ r < q
    · obtain ⟨y, y0, k⟩ := one_round (G := G) self sym apart f0 a0 c.1 c.2
      exact ⟨y, y0, fun _ _ => k⟩
    · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ c⟩
  choose y y0 k using each
  obtain ⟨i, -, least⟩ := (Finset.range (q + 1)).exists_min_image y ⟨0, by simp⟩
  refine ⟨y i, y0 i, fun r r0 rq p hp ψ run len => le_trans ?_ (k r r0 rq p hp ψ run len)⟩
  exact mul_le_mul_of_nonneg_right (least r (Finset.mem_range.mpr (by omega))) (sq_nonneg _)

#print axioms two_cont
#print axioms two_near
#print axioms slow_changed
#print axioms allowed_compact
#print axioms one_round
#print axioms new_round
end Newround
