import Unlike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- **Two different spacetimes agree on their clocks at most at finitely many moments.** Compare a moment of one spacetime with a moment of another one by what all clocks at rest show. If the clocks agree at infinitely many moments of a finite time, the two spacetimes are the same. So finitely many clocks tell almost all moments of one from all moments of the other. -/
namespace Distinct
open Clocks Proper Definite Twisted Entire Whirl Surds Brinks Priced Weber Pulses Clockrate Readings
open Filter Topology MeasureTheory

/-- The ends of a wave, a bound for the rates at all events, and a height on the axis that depends on the time in an analytic way. -/
structure Tame (H γ : ℝ → ℝ → ℝ) (E : ℝ) (h : ℝ → ℝ) : Prop where
  ends : Ends H γ E h
  level : ∃ C, ∀ ρ, 0 < ρ → ∀ τ, |H τ ρ + γ τ ρ| ≤ C
  analytic : AnalyticOnNhd ℝ (fun τ => Real.exp (2 * h τ)) Set.univ

section one
variable {H γ : ℝ → ℝ → ℝ} {E : ℝ} {h : ℝ → ℝ} (a : Tame H γ E h)
include a

/-- If the rates go to a limit at each moment, the proper times go to the proper time for the limit. -/
theorem proper_tends {l : Filter ℝ} [l.IsCountablyGenerated] (pos : ∀ᶠ ρ in l, 0 < ρ) {f : ℝ → ℝ} (lim : ∀ τ, Tendsto (fun ρ => H τ ρ + γ τ ρ) l (𝓝 (f τ))) (T : ℝ) : Tendsto (fun ρ => proper H γ ρ T) l (𝓝 (∫ τ in (0 : ℝ)..T, Real.exp (f τ / 2))) := by
  obtain ⟨C, hC⟩ := a.level
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (C / 2)) ?_ ?_ intervalIntegrable_const (Eventually.of_forall fun τ _ => (Real.continuous_exp.tendsto _).comp ((lim τ).div_const 2))
  · filter_upwards [pos] with ρ r using (swift_continuous (a.ends.smooth r)).aestronglyMeasurable
  · filter_upwards [pos] with ρ r
    refine Eventually.of_forall fun τ _ => ?_
    rw [swift, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hC ρ r τ)).2])

/-- Far away the proper time grows evenly. -/
theorem proper_away (T : ℝ) : Tendsto (fun ρ => proper H γ ρ T) atTop (𝓝 (T * Real.exp E)) := by
  have t := proper_tends a (eventually_gt_atTop 0) a.ends.far T
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, show 2 * E / 2 = E by ring] at t

/-- On the axis it is the proper time of the watch there. -/
theorem proper_axis (T : ℝ) : Tendsto (fun ρ => proper H γ ρ T) (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..T, Real.exp (h τ / 2))) := proper_tends a self_mem_nhdsWithin a.ends.axis T

theorem axis_continuous : Continuous h := by
  have c : Continuous fun τ => Real.log (Real.exp (2 * h τ)) / 2 := ((continuousOn_univ.mp a.analytic.continuousOn).log fun τ => (Real.exp_pos _).ne').div_const 2
  refine c.congr fun τ => ?_
  rw [Real.log_exp]; ring

/-- No clock stops: in a long time it shows a large proper time. -/
theorem proper_large : ∃ k, 0 < k ∧ ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → k * T ≤ proper H γ ρ T := by
  obtain ⟨C, hC⟩ := a.level
  refine ⟨Real.exp (-C / 2), Real.exp_pos _, fun ρ r T T0 => ?_⟩
  have i := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => Real.exp (-C / 2)) T0 intervalIntegrable_const ((swift_continuous (a.ends.smooth r)).intervalIntegrable 0 T) fun τ _ => Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hC ρ r τ)).1])
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at i
end one

section two
variable {H γ H' γ' : ℝ → ℝ → ℝ} {E E' : ℝ} {h h' : ℝ → ℝ} (a : Tame H γ E h) (a' : Tame H' γ' E' h')
include a a'

/-- If all clocks agree at a pair of moments, the moments are in a fixed ratio, and the watches on the axis agree as well. -/
theorem meet {t t' : ℝ} (m : ∀ q : ℚ, 0 < q → proper H γ q t = proper H' γ' q t') : t * Real.exp E = t' * Real.exp E' ∧ ∫ τ in (0 : ℝ)..t, Real.exp (h τ / 2) = ∫ τ in (0 : ℝ)..t', Real.exp (h' τ / 2) := by
  have far : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℚ) : ℝ)) atTop atTop := by
    simpa using tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have near : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := tendsto_inv_atTop_zero.comp far
      refine this.congr fun n => ?_
      simp
    · have : (0 : ℚ) < ((n + 1 : ℕ) : ℚ)⁻¹ := by positivity
      show (0 : ℝ) < _
      exact_mod_cast this
  constructor
  · refine tendsto_nhds_unique ((proper_away a t).comp far) (((proper_away a' t').comp far).congr fun n => (m _ ?_).symm)
    positivity
  · refine tendsto_nhds_unique ((proper_axis a t).comp near) (((proper_axis a' t').comp near).congr fun n => (m _ ?_).symm)
    positivity

/-- **The clocks of two different spacetimes agree at most at finitely many moments of a finite time.** -/
theorem finite_meets (ne : ¬ ∀ τ, 0 ≤ τ → h' τ = h τ) (T : ℝ) : {t | t ∈ Set.Icc 0 T ∧ ∃ t', ∀ q : ℚ, 0 < q → proper H γ q t = proper H' γ' q t'}.Finite := by
  set Z := {t | t ∈ Set.Icc 0 T ∧ ∃ t', ∀ q : ℚ, 0 < q → proper H γ q t = proper H' γ' q t'}
  by_contra inf
  obtain ⟨x, -, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf isCompact_Icc fun t ht => ht.1
  let k := Real.exp (E - E')
  have k0 : 0 < k := Real.exp_pos _
  have c := axis_continuous a
  have c' := axis_continuous a'
  have d1 : ∀ s, HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, Real.exp (h τ / 2)) (Real.exp (h s / 2)) s := fun s => by
    have f : Continuous fun τ => Real.exp (h τ / 2) := Real.continuous_exp.comp (c.div_const 2)
    exact intervalIntegral.integral_hasDerivAt_right (f.intervalIntegrable _ _) (f.stronglyMeasurableAtFilter _ _) f.continuousAt
  have d2 : ∀ s, HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, Real.exp (h' τ / 2)) (Real.exp (h' s / 2)) s := fun s => by
    have f : Continuous fun τ => Real.exp (h' τ / 2) := Real.continuous_exp.comp (c'.div_const 2)
    exact intervalIntegral.integral_hasDerivAt_right (f.intervalIntegrable _ _) (f.stronglyMeasurableAtFilter _ _) f.continuousAt
  let g := fun t => (∫ τ in (0 : ℝ)..t, Real.exp (h τ / 2)) - ∫ τ in (0 : ℝ)..(k * t), Real.exp (h' τ / 2)
  let G := fun s => Real.exp (h s / 2) - Real.exp (h' (k * s) / 2) * k
  have dg : ∀ s, HasDerivAt g (G s) s := fun s => by
    have l : HasDerivAt (fun s : ℝ => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
    exact (d1 s).sub ((d2 (k * s)).comp s l)
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun s => (dg s).continuousAt
  have zero : ∀ t ∈ Z, g t = 0 := fun t ht => by
    obtain ⟨-, t', m⟩ := ht
    obtain ⟨p, q⟩ := meet a a' m
    have e : t' = k * t := by
      have : Real.exp E' ≠ 0 := (Real.exp_pos _).ne'
      simp only [k, Real.exp_sub]
      field_simp
      linarith
    show _ - _ = _
    rw [← e, q, sub_self]
  have xz : g x = 0 := by
    have cl : IsClosed {t | g t = 0} := isClosed_eq cg continuous_const
    exact cl.closure_subset_iff.mpr zero (mem_closure_iff_clusterPt.mpr acc.clusterPt)
  have often : ∃ᶠ s in 𝓝[≠] x, G s = 0 := by
    intro never
    obtain ⟨ε, ε0, never⟩ := Metric.mem_nhdsWithin_iff.mp never
    have f := (accPt_iff_frequently.mp acc).and_eventually (Metric.ball_mem_nhds x ε0)
    obtain ⟨z, ⟨zx, zZ⟩, zb⟩ := f.exists
    have zz := zero z zZ
    have inside : ∀ s, s ≠ x → |s - x| ≤ |z - x| → G s ≠ 0 := fun s sx h => never ⟨by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Real.dist_eq] at zb
      exact h.trans_lt zb, sx⟩
    rcases lt_or_gt_of_ne zx with l | l
    · obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_zero l cg.continuousOn (zz.trans xz.symm) fun s _ => dg s
      refine inside s hs.2.ne ?_ e
      rw [abs_of_neg (by linarith [hs.2]), abs_of_neg (by linarith)]
      linarith [hs.1]
    · obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_zero l cg.continuousOn (xz.trans zz.symm) fun s _ => dg s
      refine inside s hs.1.ne' ?_ e
      rw [abs_of_pos (by linarith [hs.1]), abs_of_pos (by linarith)]
      linarith [hs.2]
  have an : AnalyticOnNhd ℝ (fun s => Real.exp (2 * h' (k * s)) * k ^ 4) Set.univ := fun s _ => by
    have l : AnalyticAt ℝ (fun s : ℝ => k * s) s := analyticAt_const.mul analyticAt_id
    exact ((a'.analytic (k * s) trivial).comp' l).mul analyticAt_const
  have all := a.analytic.eqOn_of_preconnected_of_frequently_eq an isPreconnected_univ (Set.mem_univ x) (often.mono fun s hs => by
    have e : Real.exp (h s / 2) = Real.exp (h' (k * s) / 2) * k := sub_eq_zero.mp hs
    have four : ∀ y : ℝ, Real.exp (2 * y) = Real.exp (y / 2) ^ 4 := fun y => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    show Real.exp (2 * h s) = Real.exp (2 * h' (k * s)) * k ^ 4
    rw [four, four, e, mul_pow])
  have logs : ∀ s, h s = h' (k * s) + 2 * (E - E') := fun s => by
    have e := congrArg Real.log (all (Set.mem_univ s))
    simp only [k, ← Real.exp_nat_mul, ← Real.exp_add, Real.log_exp] at e
    push_cast at e
    simp only [k]
    linarith
  have same : E' = E := by
    have l1 := (a'.ends.late.comp (tendsto_id.const_mul_atTop k0)).add_const (2 * (E - E'))
    have e := tendsto_nhds_unique (l1.congr fun s => (logs s).symm) a.ends.late
    linarith
  refine ne fun τ _ => ?_
  have e := logs τ
  simp only [k, same, sub_self, Real.exp_zero, one_mul, mul_zero, add_zero] at e
  exact e.symm
end two

section enough
variable {S : Type*} [Fintype S] {H γ : S → ℝ → ℝ → ℝ} {E : S → ℝ} {h : S → ℝ → ℝ} (a : ∀ k, Tame (H k) (γ k) (E k) (h k)) (ne : ∀ k k', k ≠ k' → ¬ ∀ τ, 0 ≤ τ → h k' τ = h k τ)
include a ne

/-- The moments until `T` at which the first clocks nearly agree with some moment of the other spacetime. -/
def Close (H γ H' γ' : ℝ → ℝ → ℝ) (p : ℕ → ℝ) (T : ℝ) (m : ℕ) : Set ℝ := {t | t ∈ Set.Icc 0 T ∧ ∃ t', 0 ≤ t' ∧ ∀ j < m + 1, |proper H γ (p j) t - proper H' γ' (p j) t'| ≤ 1 / (m + 1)}

/-- **Finitely many clocks tell almost all moments of one spacetime from all moments of the others.** The set `B k` of the other moments has the length one half at most. -/
theorem enough (T : ℝ) : ∃ (m : ℕ) (ρ : Fin (m + 1) → ℝ), (∀ j, 0 < ρ j) ∧ ∃ δ, 0 < δ ∧ ∃ B : S → Set ℝ, (∀ k, MeasurableSet (B k)) ∧ (∀ k, volume (B k) ≤ ENNReal.ofReal (1 / 2)) ∧
    ∀ k k', k ≠ k' → ∀ t ∈ Set.Icc 0 T, t ∉ B k → ∀ t', 0 ≤ t' → ∃ j, 2 * δ < |proper (H k) (γ k) (ρ j) t - proper (H k') (γ k') (ρ j) t'| := by
  classical
  haveI : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨p, hp⟩ := exists_surjective_nat {q : ℚ // 0 < q}
  let r : ℕ → ℝ := fun n => ((p n : ℚ) : ℝ)
  have r0 : ∀ n, 0 < r n := fun n => by
    have := (p n).2
    show (0 : ℝ) < ((p n : ℚ) : ℝ)
    exact_mod_cast this
  have cont : ∀ k n, Continuous (proper (H k) (γ k) (r n)) := fun k n => continuous_iff_continuousAt.mpr fun t => (proper_rate ((a k).ends.smooth (r0 n)) t).continuousAt
  have single : ∀ k k', (∀ m, IsCompact (Close (H k) (γ k) (H k') (γ k') r T m)) ∧ (k ≠ k' → Tendsto (fun m => volume (Close (H k) (γ k) (H k') (γ k') r T m)) atTop (𝓝 0)) := fun k k' => by
    obtain ⟨c, c0, hc⟩ := proper_large (a k')
    let W := (proper (H k) (γ k) (r 0) T + 1) / c
    let F : ℕ → Set (ℝ × ℝ) := fun m => (Set.Icc 0 T ×ˢ Set.Icc 0 W) ∩ {x | ∀ j < m + 1, |proper (H k) (γ k) (r j) x.1 - proper (H k') (γ k') (r j) x.2| ≤ 1 / (m + 1)}
    have cF : ∀ m, IsCompact (F m) := fun m => (isCompact_Icc.prod isCompact_Icc).inter_right (by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le ((((cont k j).comp continuous_fst).sub ((cont k' j).comp continuous_snd)).abs) continuous_const)
    have bound : ∀ m : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ t', 0 ≤ t' → (∀ j < m + 1, |proper (H k) (γ k) (r j) t - proper (H k') (γ k') (r j) t'| ≤ 1 / (m + 1)) → t' ∈ Set.Icc 0 W := fun m t ht t' t0 n => by
      refine ⟨t0, (le_div_iff₀ c0).mpr ?_⟩
      have n0 := (abs_le.mp (n 0 (Nat.succ_pos m))).1
      have up := (proper_up ((a k).ends.smooth (r0 0))).monotone ht.2
      have low := hc (r 0) (r0 0) t' t0
      have one : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      linarith
    have image : ∀ m, Close (H k) (γ k) (H k') (γ k') r T m = Prod.fst '' F m := fun m => by
      ext t
      constructor
      · rintro ⟨ht, t', t0, n⟩
        exact ⟨(t, t'), ⟨⟨ht, bound m t ht t' t0 n⟩, n⟩, rfl⟩
      · rintro ⟨⟨t, t'⟩, ⟨⟨ht, ht'⟩, n⟩, rfl⟩
        exact ⟨ht, t', ht'.1, n⟩
    have comp : ∀ m, IsCompact (Close (H k) (γ k) (H k') (γ k') r T m) := fun m => by rw [image]; exact (cF m).image continuous_fst
    refine ⟨comp, fun kk => ?_⟩
    have down : Antitone (Close (H k) (γ k) (H k') (γ k') r T) := antitone_nat_of_succ_le fun m t ⟨ht, t', t0, n⟩ => ⟨ht, t', t0, fun j hj => (n j (by omega)).trans (by push_cast; exact one_div_le_one_div_of_le (by positivity) (by linarith))⟩
    have none : volume (⋂ m, Close (H k) (γ k) (H k') (γ k') r T m) = 0 := by
      refine measure_mono_null (fun t ht => ?_) ((finite_meets (a k) (a k') (ne k k' kk) T).measure_zero volume)
      rw [Set.mem_iInter] at ht
      choose t' t0 n using fun m => (ht m).2
      have tT := (ht 0).1
      obtain ⟨x, -, φ, up, lim⟩ := isCompact_Icc.tendsto_subseq fun m => bound m t tT (t' m) (t0 m) (n m)
      refine ⟨tT, x, fun q q0 => ?_⟩
      obtain ⟨j, hj⟩ := hp ⟨q, q0⟩
      have rj : r j = q := by simp only [r, hj]
      rw [← rj]
      have l1 := (tendsto_const_nhds (x := proper (H k) (γ k) (r j) t)).sub (((cont k' j).tendsto x).comp lim)
      have l2 : Tendsto (fun m => 1 / (((φ m : ℕ) : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp up.tendsto_atTop
      have z := le_of_tendsto_of_tendsto l1.abs l2 (by
        filter_upwards [eventually_ge_atTop j] with m hm
        exact n (φ m) j (by have := up.id_le m; simp only [id] at this; omega))
      exact sub_eq_zero.mp (abs_nonpos_iff.mp z)
    rw [← none]
    exact tendsto_measure_iInter_atTop (fun m => (comp m).measurableSet.nullMeasurableSet) down ⟨0, (comp 0).measure_lt_top.ne⟩
  let N := Fintype.card S
  let ε := 1 / (2 * ((N : ℝ) + 1))
  have ε0 : 0 < ε := by positivity
  have all : ∀ᶠ m in atTop, ∀ k k', k ≠ k' → volume (Close (H k) (γ k) (H k') (γ k') r T m) ≤ ENNReal.ofReal ε := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun k' => ?_
    by_cases kk : k = k'
    · exact Eventually.of_forall fun m no => absurd kk no
    · filter_upwards [((single k k').2 kk).eventually_le_const (ENNReal.ofReal_pos.mpr ε0)] with m h _ using h
  obtain ⟨m, hm⟩ := all.exists
  refine ⟨m, fun j => r j, fun j => r0 j, 1 / (2 * ((m : ℝ) + 1)), by positivity, fun k => ⋃ k' ∈ Finset.univ.filter (fun k' => k ≠ k'), Close (H k) (γ k) (H k') (γ k') r T m, fun k => ?_, fun k => ?_, fun k k' kk t ht no t' t0 => ?_⟩
  · exact Finset.measurableSet_biUnion _ fun k' _ => ((single k k').1 m).measurableSet
  · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k' hk' => hm k k' (Finset.mem_filter.mp hk').2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have c1 : ((Finset.univ.filter fun k' => k ≠ k').card : ℝ) ≤ N := by exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right c1 ε0.le
      _ ≤ 1 / 2 := by
        simp only [ε]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
        linarith
  · by_contra near
    push_neg at near
    refine no ?_
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨k', kk, ht, t', t0, fun j hj => (near ⟨j, hj⟩).trans (le_of_eq ?_)⟩
    field_simp
end enough

section turned
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)
include α0 ν0

/-- The length along the axis is never smaller than the one of flat space, and it has a bound. -/
theorem event_level {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) : 1 ≤ event α ν false false ρ τ ∧ event α ν false false ρ τ ≤ 2 * √(2 * ((α + 2 * ν) / α) ^ 2) := by
  obtain ⟨u0, v0, -, -, o, f, -, -, g, gr⟩ := Tempo.all_pos α0 ν0 ρ0 τ
  rw [(event_surds α0 ν0 ρ0 τ).1, mid, lean]
  set β := α + 2 * ν
  have β0 : 0 < β := by positivity
  have αβ : α ≤ β := by show α ≤ α + 2 * ν; linarith
  set u := wide α ρ τ
  set v := wide β ρ τ
  have lowu : (ρ ^ 2 + τ ^ 2 + α ^ 2) / 2 ≤ u := by
    show _ ≤ (ρ ^ 2 + τ ^ 2 + α ^ 2 + √((ρ ^ 2 + τ ^ 2 + α ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2)) / 2
    linarith [Real.sqrt_nonneg ((ρ ^ 2 + τ ^ 2 + α ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2)]
  have highv : v ≤ ρ ^ 2 + τ ^ 2 + β ^ 2 := by
    show (ρ ^ 2 + τ ^ 2 + β ^ 2 + √((ρ ^ 2 + τ ^ 2 + β ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2)) / 2 ≤ _
    have : √((ρ ^ 2 + τ ^ 2 + β ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2) ≤ ρ ^ 2 + τ ^ 2 + β ^ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg τ)]⟩
    linarith
  have ratio : v / u ≤ 2 * (β / α) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ u0 (by positivity)]
    have s : α ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ α0.le αβ 2
    have x0 : 0 ≤ ρ ^ 2 + τ ^ 2 := by positivity
    calc v * α ^ 2 ≤ (ρ ^ 2 + τ ^ 2 + β ^ 2) * α ^ 2 := mul_le_mul_of_nonneg_right highv (by positivity)
      _ ≤ β ^ 2 * (ρ ^ 2 + τ ^ 2 + α ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left s x0]
      _ ≤ 2 * β ^ 2 * u := by nlinarith [mul_le_mul_of_nonneg_left lowu (sq_nonneg β)]
  have second : (v - u) * (v - τ ^ 2) / (u * v - ρ ^ 2 * τ ^ 2) ≤ v / u := by
    rw [div_le_div_iff₀ o u0]
    have k : u * (v - τ ^ 2) ≤ u * v - ρ ^ 2 * τ ^ 2 := by nlinarith [mul_nonneg f.le (sq_nonneg τ)]
    calc (v - u) * (v - τ ^ 2) * u = (v - u) * (u * (v - τ ^ 2)) := by ring
      _ ≤ v * (u * (v - τ ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ v * (u * v - ρ ^ 2 * τ ^ 2) := mul_le_mul_of_nonneg_left k v0.le
  constructor
  · have : 1 ≤ √(v / u) := Real.one_le_sqrt.mpr ((one_le_div u0).mpr (by linarith))
    linarith [Real.sqrt_nonneg ((v - u) * (v - τ ^ 2) / (u * v - ρ ^ 2 * τ ^ 2))]
  · linarith [Real.sqrt_le_sqrt ratio, Real.sqrt_le_sqrt (second.trans ratio)]

/-- The function `γ` grows outwards, from zero on the axis to twice the energy. -/
theorem tempo_level {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) : 0 ≤ Tempo.tempo α ν ρ τ ∧ Tempo.tempo α ν ρ τ ≤ 2 * worth α ν := by
  have d := fun r (r0 : 0 < r) => (Entire.tempo_rate α0 ν0 τ r r0).2
  have mono : MonotoneOn (fun ρ => Tempo.tempo α ν ρ τ) (Set.Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun r r0 => (d r r0).continuousAt.continuousWithinAt) (fun r hr => (d r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr => by
    have r0 : (0 : ℝ) < r := interior_subset hr
    rw [(d r r0).deriv]
    positivity
  constructor
  · refine le_of_tendsto (tempo_axis α0 ν0 τ) ?_
    filter_upwards [Ioo_mem_nhdsGT ρ0] with r hr using mono hr.1 ρ0 hr.2.le
  · refine ge_of_tendsto (tempo_far α0 ν0 τ) ?_
    filter_upwards [eventually_ge_atTop ρ] with r hr using mono ρ0 (ρ0.trans_le hr) hr

/-- **The spacetimes with both polarizations.** -/
theorem turned_tame : Tame (Entire.height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) (worth α ν) fun τ => Real.log (shape α ν false false τ) where
  ends := turned_ends α0 ν0
  level := by
    refine ⟨Real.log (2 * √(2 * ((α + 2 * ν) / α) ^ 2)) + 2 * worth α ν, fun ρ ρ0 τ => ?_⟩
    obtain ⟨e1, e2⟩ := event_level α0 ν0 ρ0 τ
    obtain ⟨t1, t2⟩ := tempo_level α0 ν0 ρ0 τ
    have h1 : 0 ≤ Entire.height α ν τ ρ := Real.log_nonneg e1
    have h2 : Entire.height α ν τ ρ ≤ Real.log (2 * √(2 * ((α + 2 * ν) / α) ^ 2)) := Real.log_le_log (by show 0 < event α ν false false ρ τ; linarith) e2
    show |Entire.height α ν τ ρ + Tempo.tempo α ν ρ τ| ≤ _
    rw [abs_of_nonneg (add_nonneg h1 t1)]
    exact add_le_add h2 t2
  analytic τ _ := by
    have e : ∀ τ, Real.exp (2 * Real.log (shape α ν false false τ)) = ((α + 2 * ν) ^ 2 + τ ^ 2 + (α + 2 * ν) * force α ν) ^ 2 / ((α ^ 2 + τ ^ 2) * ((α + 2 * ν) ^ 2 + τ ^ 2)) := fun τ => by
      rw [← shape_sq, ← Real.log_rpow (shape_pos α0 ν0 τ), Real.exp_log (Real.rpow_pos_of_pos (shape_pos α0 ν0 τ) _), Real.rpow_two]
    simp only [e]
    have id : AnalyticAt ℝ (fun τ : ℝ => τ) τ := analyticAt_id
    have sq := id.pow 2
    exact (((analyticAt_const.add sq).add analyticAt_const).pow 2).div ((analyticAt_const.add sq).mul (analyticAt_const.add sq)) (by have : 0 < α + 2 * ν := (by positivity); positivity)
end turned

section pulses
variable {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re)
include hL

theorem rise_level : ∃ C, ∀ τ, |rise L τ| ≤ C := by
  induction L with
  | nil => exact ⟨0, fun τ => by simp [rise]⟩
  | cons p L ih =>
    obtain ⟨C, hC⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have p0 := hL p List.mem_cons_self
    refine ⟨|2 * p.2| * p.1.re⁻¹ + C, fun τ => ?_⟩
    have e : rise (p :: L) τ = 2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re + rise L τ := by simp [rise]
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hC τ))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _)
    rw [norm_inv]
    refine inv_anti₀ p0 ((le_abs_self _).trans (le_of_eq_of_le ?_ (Complex.abs_re_le_norm (p.1 + τ * Complex.I))))
    simp

theorem rise_analytic : AnalyticOnNhd ℝ (rise L) Set.univ := fun τ _ => by
  induction L with
  | nil => exact (analyticAt_const (v := (0 : ℝ))).congr (Eventually.of_forall fun τ => by simp [rise])
  | cons p L ih =>
    have n : p.1 + τ * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith [hL p List.mem_cons_self]
    have a : AnalyticAt ℝ (fun τ : ℝ => (p.1 + τ * Complex.I)⁻¹) τ := (analyticAt_const.add ((Complex.ofRealCLM.analyticAt τ).mul analyticAt_const)).inv n
    have b : AnalyticAt ℝ (fun τ : ℝ => 2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re) τ := analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp a)
    exact (b.add (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))).congr (Eventually.of_forall fun τ => by simp [rise])

theorem height_level : ∃ C, ∀ ρ τ, |Pulses.height L ρ τ| ≤ C := by
  obtain ⟨C, hC⟩ := rise_level hL
  refine ⟨C, fun ρ τ => ?_⟩
  rw [height_mean hL, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := Least.around) (f := fun θ => rise L (τ + ρ * Real.cos θ)) (C := C) (Eventually.of_forall fun θ => hC _)
  simpa using h

theorem gamma_level {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) : 0 ≤ Clockrate.gamma L ρ τ ∧ Clockrate.gamma L ρ τ ≤ 2 * Fleet.energy L := by
  have d := fun r => gamma_space hL r τ
  have mono : MonotoneOn (fun ρ => Clockrate.gamma L ρ τ) (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => (d r).differentiableAt.differentiableWithinAt) fun r hr => by
    have r0 : (0 : ℝ) ≤ r := interior_subset hr
    rw [(d r).deriv]
    positivity
  constructor
  · have := mono (Set.mem_Ici.mpr le_rfl) ρ0.le ρ0.le
    simpa only [gamma_axis] using this
  · refine ge_of_tendsto (gamma_far hL τ) ?_
    filter_upwards [eventually_ge_atTop ρ] with r hr using mono ρ0.le (ρ0.le.trans hr) hr

/-- **The spacetimes with any number of pulses.** -/
theorem train_tame : Tame (tall L) (quick L) (Fleet.energy L) (rise L) where
  ends := train_ends hL
  level := by
    obtain ⟨C, hC⟩ := height_level hL
    refine ⟨C + 2 * Fleet.energy L, fun ρ ρ0 τ => ?_⟩
    obtain ⟨g1, g2⟩ := gamma_level hL ρ0 τ
    refine (abs_add_le _ _).trans (add_le_add (hC ρ τ) ?_)
    show |Clockrate.gamma L ρ τ| ≤ _
    rwa [abs_of_nonneg g1]
  analytic τ _ := (analyticAt_const.mul (rise_analytic hL τ trivial)).rexp
end pulses

#print axioms proper_tends
#print axioms proper_away
#print axioms proper_axis
#print axioms axis_continuous
#print axioms proper_large
#print axioms meet
#print axioms finite_meets
#print axioms enough
#print axioms event_level
#print axioms tempo_level
#print axioms turned_tame
#print axioms rise_level
#print axioms rise_analytic
#print axioms height_level
#print axioms gamma_level
#print axioms train_tame
end Distinct
