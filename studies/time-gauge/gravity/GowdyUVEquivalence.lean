import GowdyUVEnsemble
import HJSqueezeLaw

/-!
# The rescaled position laws have identical null events

A common larger diagonal Gaussian is compared with each coordinate
standard deviation. Both comparison ratios lie in [1,1+εₙ] with
summable εₙ. The existing product likelihood then proves mutual
absolute continuity on the full sequence space.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real MeasureTheory ProbabilityTheory Filter ADM.Quantum.HJ
open scoped ENNReal Topology
set_option maxHeartbeats 900000

private theorem comparable {r ε : ℕ → ℝ} (hr : ∀ n, 1 ≤ r n)
    (hε : Summable ε) (he : ∀ n, r n ≤ 1+ε n) :
    Sample.law r ≪ Sample.noise ∧ Sample.noise ≪ Sample.law r := by
  have hn (n : ℕ) : 0 ≤ ε n := by linarith [hr n, he n]
  have h : Sample.Squeeze.normalizer r ≤ ENNReal.ofReal (Real.exp (∑' n, ε n)) := by
    refine iSup_le fun S => ?_
    rw [Sample.Squeeze.prefixMass, ← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => zero_le_one.trans (hr i))]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (Finset.prod_le_prod (fun i _ => zero_le_one.trans (hr i))
      (fun i _ => (he i).trans (show 1+ε i ≤ Real.exp (ε i) from
        by rw [add_comm]; exact Real.add_one_le_exp _))) ?_
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hε.sum_le_tsum S fun i _ => hn i)
  exact Sample.Squeeze.equivalent hr (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne

private theorem sandwich {r ε : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hε : Summable ε) (hn : ∀ n, 0 ≤ ε n)
    (h : ∀ n, 1 ≤ r n ^ 2 * (1+ε n) ∧ r n ^ 2 ≤ 1+ε n) :
    Sample.law r ≪ Sample.noise ∧ Sample.noise ≪ Sample.law r := by
  let R := fun n => √(1+ε n)
  have hp (n : ℕ) : 1 ≤ R n := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (hn n))
  have hq (n : ℕ) : R n ^ 2 = 1+ε n := Real.sq_sqrt (add_nonneg zero_le_one (hn n))
  have hb (n : ℕ) : R n ≤ 1+ε n := by
    rw [← hq]
    nlinarith only [hp n]
  have ha (n : ℕ) : 1 ≤ R n / r n := by
    rw [le_div_iff₀ (hr n), one_mul]
    exact le_of_sq_le_sq ((h n).2.trans_eq (hq n).symm) (zero_le_one.trans (hp n))
  have hd (n : ℕ) : R n / r n ≤ 1+ε n := by
    rw [div_le_iff₀ (hr n)]
    apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg zero_le_one (hn n)) (hr n).le)
    rw [hq,mul_pow]
    have e := mul_le_mul_of_nonneg_left (h n).1 (add_nonneg zero_le_one (hn n))
    linear_combination e
  obtain ⟨a,b⟩ := comparable hp hε hb
  obtain ⟨c,d⟩ := comparable ha hε hd
  have e : (Sample.law (fun n => R n / r n)).map (Sample.scale r) = Sample.law R := by
    rw [scale_law]
    exact congrArg Sample.law (funext fun n => mul_div_cancel₀ _ (hr n).ne')
  have f := c.map (Sample.measurable_scale r)
  have g := d.map (Sample.measurable_scale r)
  rw [e] at f g
  exact ⟨g.trans a,b.trans f⟩

variable {s t u r : ℝ}

theorem spread_equivalent (hs : 0 < s) (ht : 0 < t) :
    Sample.law (spread s t) ≪ Sample.noise ∧ Sample.noise ≪ Sample.law (spread s t) := by
  refine sandwich (spread_pos hs ht) (summable_excess (min s t)) (fun _ => excess_nonneg _ _) ?_
  intro n
  rw [spread_sq]
  exact position_bounds (freq_pos n) hs ht

theorem y_ac (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) :
    yLaw s t ≪ yLaw r u := by
  have h := ((spread_equivalent hs ht).1.trans (spread_equivalent hr hu).2).map
    (Sample.measurable_scale (fun n => 1/√(2*freq n)))
  rw [scale_law,scale_law] at h
  simpa only [yLaw,sigmaY,one_div,inv_mul_eq_div] using h

theorem y_equivalent (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (E : Set (ℕ → ℝ)) :
    yLaw s t E = 0 ↔ yLaw r u E = 0 :=
  ⟨fun h => y_ac hr hu hs ht h, fun h => y_ac hs ht hr hu h⟩

theorem no_scaled_reading {α : Type*} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (read : (ℕ → ℝ) → α) {b d : α} (h : ∀ᵐ y ∂yLaw s t, read y = b)
    (g : ∀ᵐ y ∂yLaw r u, read y = d) : b = d := by
  have h' := (y_ac hs ht hr hu).ae_le g
  obtain ⟨_,e,e'⟩ := (h.and h').exists
  exact e.symm.trans e'

/-- The unscaled laws have the same null events exactly at the same
final time, even when their scaled preparation times differ. -/
theorem q_ac_iff (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) :
    qLaw s t ≪ qLaw r u ↔ t = u := by
  constructor
  · intro h
    have e := h.ae_le (recovered hr hu)
    obtain ⟨_,h₁,h₂⟩ := ((recovered hs ht).and e).exists
    exact h₁.symm.trans h₂
  · rintro rfl
    have e := (y_ac hs ht hr ht).map (Sample.measurable_scale (fun _ => 1/√t))
    unfold yLaw at e
    rw [scale_law,scale_law] at e
    simpa only [qLaw,sigmaQ,one_div,inv_mul_eq_div] using e

#print axioms spread_equivalent
#print axioms y_ac
#print axioms y_equivalent
#print axioms no_scaled_reading
#print axioms q_ac_iff

end ADM.Gowdy.UV
