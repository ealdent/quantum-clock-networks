import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/- Every order of the expansion in the strength of gravity, for real solutions in place of series. The variable is z, one over the size, and late
   times are z → 0. When what grows is taken out, the equation of each order is regular at z = 0. Then each order has a limit. -/
namespace Ladder
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The orders below w, and zero in place of the others. -/
def past (y : ℕ → ℝ → E) (w : ℕ) (z : ℝ) : ℕ → E := fun j => if j < w then y j z else 0

/-- **The equations, order by order.** The change of order w is linear in this order. A and b may depend on z and on the orders below, in any
    continuous way, up to z = 0. -/
def Climbs (A : ℕ → ℝ × (ℕ → E) → E →L[ℝ] E) (b : ℕ → ℝ × (ℕ → E) → E) (y : ℕ → ℝ → E) (t : ℝ) : Prop :=
  ∀ w, ∀ z ∈ Ioc 0 t, HasDerivWithinAt (y w) (A w (z, past y w z) (y w z) + b w (z, past y w z)) (Ioc 0 t) z

/-- A solution of a linear equation with bounded coefficients is bounded down to z = 0. -/
theorem stays_bounded {f f' : ℝ → E} {t K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (d : ∀ z ∈ Ioc 0 t, HasDerivWithinAt f (f' z) (Ioc 0 t) z) (r : ∀ z ∈ Ioc 0 t, ‖f' z‖ ≤ K * ‖f z‖ + M) :
    ∀ z ∈ Ioc 0 t, ‖f z‖ ≤ (‖f t‖ + 1) * Real.exp ((K + M + 1) * t) := by
  intro z hz
  have tpos : 0 < t := hz.1.trans_le hz.2
  have maps : MapsTo (fun x => t - x) (Icc 0 (t - z)) (Ioc 0 t) := fun x hx => ⟨by linarith [hx.2, hz.1], by linarith [hx.1]⟩
  have maps' : ∀ x ∈ Ico 0 (t - z), MapsTo (fun x => t - x) (Ici x ∩ Iio (t - z)) (Ioc 0 t) := fun x hx y hy => by
    have h1 : x ≤ y := hy.1
    have h2 : y < t - z := hy.2
    exact ⟨by linarith [hz.1], by linarith [hx.1]⟩
  have cf : ContinuousOn f (Ioc 0 t) := fun x hx => (d x hx).continuousWithinAt
  have c : ContinuousOn (fun x => f (t - x)) (Icc 0 (t - z)) := cf.comp (continuousOn_const.sub continuousOn_id) maps
  have g := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun x => f (t - x)) (f' := fun x => -f' (t - x)) (B := fun x => (‖f t‖ + 1) * Real.exp ((K + M + 1) * x))
    (B' := fun x => (‖f t‖ + 1) * (Real.exp ((K + M + 1) * x) * (K + M + 1))) c
    (fun x hx => by
      have h0 := d (t - x) (maps ⟨hx.1, hx.2.le⟩)
      have h1 : HasDerivWithinAt (fun x : ℝ => t - x) (-1) (Ici x ∩ Iio (t - z)) x := ((hasDerivAt_id x).const_sub t).hasDerivWithinAt
      have h2 := h0.scomp x h1 (maps' x hx)
      rw [neg_one_smul] at h2
      exact h2.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2))))
    (by simp) (by fun_prop)
    (fun x _ => by
      have h1 : HasDerivAt (fun x : ℝ => (K + M + 1) * x) (K + M + 1) x := by simpa using (hasDerivAt_id x).const_mul (K + M + 1)
      exact (h1.exp.const_mul _).hasDerivWithinAt)
    (fun x hx e => by
      rw [norm_neg]
      refine (r _ (maps ⟨hx.1, hx.2.le⟩)).trans_lt ?_
      rw [e]
      have e1 : 1 ≤ Real.exp ((K + M + 1) * x) := Real.one_le_exp (mul_nonneg (by linarith) hx.1)
      have e2 : 1 ≤ (‖f t‖ + 1) * Real.exp ((K + M + 1) * x) := by nlinarith [norm_nonneg (f t)]
      nlinarith)
  have g' := g (x := t - z) ⟨by linarith [hz.2], le_rfl⟩
  simp only [sub_sub_cancel] at g'
  refine g'.trans ?_
  have : (K + M + 1) * (t - z) ≤ (K + M + 1) * t := by nlinarith [hz.1]
  gcongr

/-- If the rate is bounded, there is a limit at z = 0, and the distance to it is at most the bound times z. -/
theorem lands [CompleteSpace E] {f f' : ℝ → E} {t C : ℝ} (ht : 0 < t) (d : ∀ z ∈ Ioc 0 t, HasDerivWithinAt f (f' z) (Ioc 0 t) z) (r : ∀ z ∈ Ioc 0 t, ‖f' z‖ ≤ C) :
    ∃ L, ∀ z ∈ Ioc 0 t, ‖f z - L‖ ≤ C * z := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (r t ⟨ht, le_rfl⟩)
  have lip : ∀ x ∈ Ioc 0 t, ∀ y ∈ Ioc 0 t, ‖f y - f x‖ ≤ C * ‖y - x‖ := fun x hx y hy => (convex_Ioc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le d r hx hy
  have cau : Cauchy (map f (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    have δ0 : 0 < min t (ε / (C + 1)) := lt_min ht (by positivity)
    refine ⟨f '' Ioo 0 (min t (ε / (C + 1))), image_mem_map (Ioo_mem_nhdsGT δ0), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have a := lip y ⟨hy.1, (hy.2.trans_le (min_le_left _ _)).le⟩ x ⟨hx.1, (hx.2.trans_le (min_le_left _ _)).le⟩
    have b : ‖x - y‖ < ε / (C + 1) := by
      rw [Real.norm_eq_abs, abs_lt]
      have := hx.2.trans_le (min_le_right _ _); have := hy.2.trans_le (min_le_right _ _)
      constructor <;> linarith [hx.1, hy.1]
    rw [dist_eq_norm]
    calc _ ≤ C * ‖x - y‖ := a
      _ ≤ (C + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      _ < (C + 1) * (ε / (C + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨L, hL⟩ := CompleteSpace.complete cau
  refine ⟨L, fun z hz => ?_⟩
  have l1 : Tendsto (fun x => ‖f z - f x‖) (𝓝[>] 0) (𝓝 ‖f z - L‖) := (tendsto_const_nhds.sub hL).norm
  have l2 : Tendsto (fun x : ℝ => C * ‖z - x‖) (𝓝[>] 0) (𝓝 (C * ‖z - 0‖)) := ((continuous_const.mul (continuous_const.sub continuous_id).norm).tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto l1 l2 (by filter_upwards [Ioc_mem_nhdsGT ht] with x hx using lip x hx z hz)
  rwa [sub_zero, Real.norm_of_nonneg hz.1.le] at this

/-- **Every order has a limit, for every start.** The solution begins at any size, with any values. The order w is then as near to its limit as a number times
    one over the size. In particular it does not grow like a logarithm. -/
theorem every_order [CompleteSpace E] {A : ℕ → ℝ × (ℕ → E) → E →L[ℝ] E} {b : ℕ → ℝ × (ℕ → E) → E} {y : ℕ → ℝ → E} {t : ℝ} (ht : 0 < t) (cA : ∀ w, Continuous (A w)) (cb : ∀ w, Continuous (b w))
    (s : Climbs A b y t) (w : ℕ) : ∃ L C, ∀ z ∈ Ioc 0 t, ‖y w z - L‖ ≤ C * z := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    choose! L C h using ih
    -- the lower orders, with their limits put in at z = 0, are continuous
    set g : ℝ → ℝ × (ℕ → E) := fun z => (z, fun j => if j < w then (if z ≤ 0 then L j else y j z) else 0) with hg
    have cg : ContinuousOn g (Icc 0 t) := by
      refine continuousOn_id.prodMk (continuousOn_pi.mpr fun j => ?_)
      by_cases hj : j < w
      · simp only [hj, if_true]
        intro z hz
        rcases hz.1.eq_or_lt with e | pos
        · subst e
          have l : Tendsto (fun x : ℝ => C j * x) (𝓝[Icc 0 t] 0) (𝓝 0) := by
            have : Tendsto (fun x : ℝ => C j * x) (𝓝 0) (𝓝 (C j * 0)) := (continuous_const.mul continuous_id).tendsto 0
            rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
          rw [ContinuousWithinAt, if_pos le_rfl, tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
          filter_upwards [self_mem_nhdsWithin] with x hx
          rcases hx.1.eq_or_lt with e | p
          · subst e; simp
          · rw [if_neg (not_le.mpr p)]; exact h j hj x ⟨p, hx.2⟩
        · have c1 := (s j z ⟨pos, hz.2⟩).continuousWithinAt
          have c2 : ContinuousWithinAt (y j) (Icc 0 t) z := c1.mono_of_mem_nhdsWithin (by
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds pos)] with x hx p using ⟨p, hx.2⟩)
          refine c2.congr_of_eventuallyEq ?_ (if_neg (not_le.mpr pos))
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds pos)] with x p using if_neg (not_le.mpr p)
      · simp only [hj, if_false]; exact continuousOn_const
    have eg : ∀ z ∈ Ioc 0 t, g z = (z, past y w z) := fun z hz => by
      simp only [hg, if_neg (not_le.mpr hz.1)]; rfl
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ((cA w).comp_continuousOn cg)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((cb w).comp_continuousOn cg)
    have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, ht.le⟩)
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht.le⟩)
    have rate : ∀ z ∈ Ioc 0 t, ‖A w (z, past y w z) (y w z) + b w (z, past y w z)‖ ≤ K * ‖y w z‖ + M := fun z hz => by
      have k := hK z ⟨hz.1.le, hz.2⟩
      have m := hM z ⟨hz.1.le, hz.2⟩
      simp only [Function.comp, eg z hz] at k m
      refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_) m)
      gcongr
    have bd := stays_bounded K0 M0 (s w) rate
    obtain ⟨L', hL'⟩ := lands (C := K * ((‖y w t‖ + 1) * Real.exp ((K + M + 1) * t)) + M) ht (s w) fun z hz => (rate z hz).trans (by have := bd z hz; gcongr)
    exact ⟨L', _, hL'⟩

#print axioms stays_bounded
#print axioms lands
#print axioms every_order
end Ladder
