import Evolve
import Suffices

/- **Time out of interacting gravitational waves.** The vacuum of the theory with both polarizations never changes. It is the only such state. Almost every question about the waves, asked in this state that never changes, tells the time and the law of motion. -/
namespace Emergent
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve
open Filter Topology Typical
open scoped ComplexConjugate InnerProductSpace

/-- **The theory is a universe with an energy operator and an unchanging state**, the vacuum. -/
theorem world : World time into (fun t q => pass t q) energy (innerₛₗ ℂ empty) where
  none := time_zero
  add := time_add
  cont x := by
    have c : ContinuousAt (fun t => time t x) 0 := by
      have near : ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ), ‖time t x - x‖ < ε := fun ε e => by
        obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp into_dense x (ε / 3) (by positivity)
        rw [dist_eq_norm] at hq
        have := (moves q).continuousAt
        have := Metric.continuousAt_iff.mp this (ε / 3) (by positivity)
        obtain ⟨δ, dp, hd⟩ := this
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) dp] with t ht
        have a := hd ht
        rw [dist_eq_norm, time_zero] at a
        have b : ‖time t x - time t (into q)‖ < ε / 3 := by rw [← map_sub, (time t).norm_map]; exact hq
        have d : ‖into q - x‖ < ε / 3 := by rw [norm_sub_rev]; exact hq
        calc ‖time t x - x‖ = ‖(time t x - time t (into q)) + (time t (into q) - into q) + (into q - x)‖ := by congr 1; abel
          _ ≤ ‖time t x - time t (into q)‖ + ‖time t (into q) - into q‖ + ‖into q - x‖ := norm_add₃_le
          _ < ε := by linarith
      rw [Metric.continuousAt_iff']
      intro ε e
      filter_upwards [near ε e] with t ht
      rwa [dist_eq_norm, time_zero]
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have e : (fun t => time t x) = fun t => time s (time (t - s) x) := by
      funext t
      rw [← time_add, add_sub_cancel]
    rw [e]
    have : ContinuousAt (fun t : ℝ => time (t - s) x) s := by
      refine ContinuousAt.comp (g := fun t => time t x) (f := fun t => t - s) ?_ (by fun_prop)
      simpa using c
    exact (time s).continuous.continuousAt.comp this
  energy := moves
  stays t q := (time_into t q).symm
  still t q := by
    change ⟪empty, pass t q⟫_ℂ = ⟪empty, q⟫_ℂ
    conv_lhs => rw [← pass_empty t]
    exact (pass t).inner_map_map _ _

theorem away_time : Tendsto (fun t : ℝ => ‖(later t).1‖) (comap (fun t : ℝ => |t|) atTop) atTop := by
  have : (fun t : ℝ => ‖(later t).1‖) = fun t => |t| := by
    funext t
    simp [later]
  rw [this]
  exact tendsto_comap

/-- **A state that has nothing in common with the vacuum never comes back.** -/
theorem gone {q : Waves} (h : ⟪empty, q⟫_ℂ = 0) : Suffices.Gone time into q := fun r => by
  have := far away_time r q
  rw [h, mul_zero] at this
  refine this.congr fun t => ?_
  rw [time_into, into.inner_map_map]
  rfl

/-- A wave of the second polarization: one letter `T^{12}` on the vacuum. -/
noncomputable def crossed (z : Right) : Waves := create false true z empty

theorem crossed_vacuum (z : Right) : ⟪empty, crossed z⟫_ℂ = 0 := by
  have h : product (back vac) (entry false true z vac) = 0 := by rw [back_vac, product_comm, product_entry, lower_vac, if_neg (by decide), map_zero]
  exact h

theorem crossed_self (y z : Right) : ⟪crossed y, crossed z⟫_ℂ = (conj y.1 + z.1) / ((conj y.1 + z.1) ^ 2 - 1) := by
  have h : product (back (entry false true y vac)) (entry false true z vac) = (conj y.1 + z.1) / ((conj y.1 + z.1) ^ 2 - 1) := by
    have v : product vac (entry false false z vac) = 1 := by rw [product_comm, product_entry, lower_vac, if_pos rfl, vac, product_state, meet_bare, close_bare]
    rw [back_entry, back_vac, product_entry, exchange]
    simp only [lower_vac, Fintype.sum_bool, map_smul, map_add, map_zero, smul_zero, if_true, reduceCtorEq, if_false, smul_eq_mul, v, show y.bar.1 = conj y.1 from rfl]
    ring
  exact h

theorem crossed_ne (z : Right) : crossed z ≠ 0 := fun e => by
  have h := crossed_self z z
  rw [e, inner_zero_left] at h
  have a := sum_ne z.bar z
  have b := square_ne z.bar z
  exact div_ne_zero a b h.symm

/-- **Time and law from almost every question about interacting gravitational waves.** The universe is in the vacuum, which never changes. Near every question with two or more "yes" states there is one that tells time and law: the rest of the universe that it sees changes, its bare readings fit one time and no other, up to the zero point, the unit and the direction, and they fix the law. -/
theorem emerges (k : ℕ) : Dense {c : Fin (k + 2) → Waves | Bare.Tells time into (innerₛₗ ℂ empty) c} := by
  let z : Right := ⟨1, by norm_num⟩
  have ne : ‖crossed z‖ ≠ 0 := norm_ne_zero_iff.mpr (crossed_ne z)
  refine Suffices.measured world rfl (fun e => ?_) into_dense (x := ((‖crossed z‖⁻¹ : ℝ) : ℂ) • crossed z) (gone ?_) ?_ k
  · have := empty_length
    rw [e, norm_zero] at this
    exact zero_ne_one this
  · rw [inner_smul_right, crossed_vacuum, mul_zero]
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ ne]

/-- **The vacuum is the only state that never changes.** -/
theorem alone {x : Space} (h : ∀ t, time t x = x) : x = ⟪into empty, x⟫_ℂ • into empty := by
  have l : ∀ (r : Waves) (x : Space), Tendsto (fun t => ⟪into r, time t x⟫_ℂ) (comap (fun t : ℝ => |t|) atTop) (𝓝 (⟪r, empty⟫_ℂ * ⟪into empty, x⟫_ℂ)) := fun r x => by
    rw [Metric.tendsto_nhds]
    intro ε e
    set C := ‖into r‖ + ‖⟪r, empty⟫_ℂ‖ + 1
    have cp : 0 < C := by positivity
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp into_dense x (ε / (2 * C)) (by positivity)
    rw [dist_eq_norm] at hq
    have := far away_time r q
    filter_upwards [Metric.tendsto_nhds.mp this (ε / 2) (by positivity)] with t ht
    rw [dist_eq_norm] at ht ⊢
    have a : ⟪into r, time t (into q)⟫_ℂ = ⟪r, slide (later t) q⟫_ℂ := by rw [time_into, into.inner_map_map]; rfl
    have b : ⟪into empty, into q⟫_ℂ = ⟪empty, q⟫_ℂ := into.inner_map_map _ _
    have one : ‖into empty‖ = 1 := by rw [into.norm_map, empty_length]
    have e1 : ‖⟪into r, time t x - time t (into q)⟫_ℂ‖ ≤ ‖into r‖ * ‖x - into q‖ := by
      rw [← map_sub]
      exact (norm_inner_le_norm _ _).trans (by rw [(time t).norm_map])
    have e2 : ‖⟪r, empty⟫_ℂ * ⟪into empty, into q - x⟫_ℂ‖ ≤ ‖⟪r, empty⟫_ℂ‖ * ‖x - into q‖ := by
      rw [norm_mul, norm_sub_rev x]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by rw [one, one_mul])) (norm_nonneg _)
    have s : ⟪into r, time t x⟫_ℂ - ⟪r, empty⟫_ℂ * ⟪into empty, x⟫_ℂ = ⟪into r, time t x - time t (into q)⟫_ℂ + (⟪r, slide (later t) q⟫_ℂ - ⟪r, empty⟫_ℂ * ⟪empty, q⟫_ℂ) + ⟪r, empty⟫_ℂ * ⟪into empty, into q - x⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, a, b]
      ring
    rw [s]
    have t1 : (‖into r‖ + ‖⟪r, empty⟫_ℂ‖) * ‖x - into q‖ ≤ C * ‖x - into q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have t2 : C * ‖x - into q‖ < ε / 2 := by
      have := mul_lt_mul_of_pos_left hq cp
      have e : C * (ε / (2 * C)) = ε / 2 := by field_simp
      rwa [e] at this
    refine (norm_add₃_le).trans_lt ?_
    linarith [add_mul ‖into r‖ ‖⟪r, empty⟫_ℂ‖ ‖x - into q‖]
  have ne : (comap (fun t : ℝ => |t|) atTop).NeBot := comap_neBot fun s hs => by
    obtain ⟨a, ha⟩ := mem_atTop_sets.mp hs
    exact ⟨|a|, ha _ (by rw [abs_abs]; exact le_abs_self a)⟩
  have key : ∀ r : Waves, ⟪into r, x⟫_ℂ = ⟪into r, ⟪into empty, x⟫_ℂ • into empty⟫_ℂ := fun r => by
    have := l r x
    simp only [h] at this
    rw [tendsto_nhds_unique tendsto_const_nhds this, inner_smul_right, into.inner_map_map, mul_comm]
  have f : (fun v => ⟪v, x⟫_ℂ) = fun v => ⟪v, ⟪into empty, x⟫_ℂ • into empty⟫_ℂ := into_dense.equalizer (by fun_prop) (by fun_prop) (funext key)
  exact ext_inner_left ℂ fun v => congrFun f v

#print axioms world
#print axioms away_time
#print axioms gone
#print axioms crossed_vacuum
#print axioms crossed_self
#print axioms crossed_ne
#print axioms emerges
#print axioms alone
end Emergent
