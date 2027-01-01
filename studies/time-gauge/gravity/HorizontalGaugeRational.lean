import HorizontalGaugeAlgebra

/-! # Invariant polynomial approximation on bounded supports

The upper bound on the inputs is used only at fixed resolution.
There is no need to bound approximation degrees as the resolution
changes. Positivity of the denominator is strict. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

private def iter (g f : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => g + f * iter g f n

private theorem iter_eq (g d K : ℝ) (hd : 0 < d) (n : ℕ) :
    iter (g / K) (1 - d / K) n = g/d * (1 - (1 - d / K)^n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter,ih,pow_succ]
    by_cases hk : K = 0
    · simp [hk]
    field_simp
    ring

private theorem built_iter (x : V) (g d : Data → Data → ℝ) (K : ℝ)
    (hg : Built x g) (hd : Built x d) (n : ℕ) :
    Built x (fun U B => iter (g U B/K) (1-d U B/K) n) := by
  induction n with
  | zero => exact Built.number 0
  | succ n ih =>
    simpa only [div_eq_mul_inv,iter] using (hg.mul (Built.number K⁻¹)).add
      (((Built.number 1).sub (hd.mul (Built.number K⁻¹))).mul ih)

theorem recovery_polynomials (K : ℝ) (r : ℕ) (x v : V) (j : ℕ) :
    ∃ p : ℕ → Formula, ∀ U B : Data, (∀ y, |U y| ≤ K) → (∀ y, |B y| ≤ K) →
      (∀ n, 0 ≤ (p n).eval x U B ∧ (p n).eval x U B ≤ 1) ∧
      Tendsto (fun n => (p n).eval x U B) atTop (𝓝 (output r x v j U B)) := by
  obtain ⟨q,hq⟩ := invariant_bottom r x v j
  let D := q.bound K
  choose p hp using fun n => built_iter x _ _ D (invariant_top r x v j)
    (invariant_bottom r x v j) n
  refine ⟨p,?_⟩
  intro U B hu hb
  have hd := bottom_pos r x v j U B
  have hD : bottom r x v j U B ≤ D := by
    rw [← hq]
    exact (le_abs_self _).trans (q.estimate x hu hb)
  let a := 1 - bottom r x v j U B / D
  have hpos := hd.trans_le hD
  have h0 : 0 ≤ a := sub_nonneg.mpr ((div_le_one hpos).mpr hD)
  have h1 : a < 1 := sub_lt_self _ (div_pos hd hpos)
  have out := output_bound r x v j U B
  have he (n : ℕ) : (p n).eval x U B = output r x v j U B * (1-a^n) := by
    exact (hp n U B).trans (iter_eq (top r x v j U B) _ D hd n)
  simp only [he]
  refine ⟨fun n => ?_,?_⟩
  · have h2 := pow_le_one₀ h0 h1.le (n:=n)
    exact ⟨mul_nonneg out.1 (sub_nonneg.mpr h2),
      (mul_le_of_le_one_right out.1 (sub_le_self _ (pow_nonneg h0 n))).trans out.2⟩
  simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_sub 1).const_mul
    (output r x v j U B))

#print axioms recovery_polynomials
end Kinetic
end ADM.MovingGauge.Horizontal
