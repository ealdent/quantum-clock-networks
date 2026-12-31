import SplitLimitGrid
import SplitLimitJets

/-!
A periodic Riemann-sum argument. The average over the orbit of the grid
translation group preserves the torus integral. It has oscillation bounded
by that of the original function on distances of at most one grid spacing.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

def orbit (n : ℕ) (f : R) : R := (count n)⁻¹ • ∑ s : Site n, translate (node n s) f

theorem orbit_avg (n : ℕ) (f : R) : avg (orbit n f) = avg f := by
  rw [orbit, map_smul, map_sum, smul_eq_mul]
  simp only [avg_translate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site]
  rw [← mul_assoc, inv_mul_cancel₀ (count_pos n).ne', one_mul]

theorem orbit_eval (n : ℕ) (f : R) (x : Point) :
    eval x (orbit n f) = (count n)⁻¹ * ∑ s : Site n, eval (x + node n s) f := by
  simp only [orbit, map_smul, map_sum, eval_translate, smul_eq_mul]

theorem orbit_period (n : ℕ) (f : R) (x : Point) (k : Offset) :
    eval (x + offset n k) (orbit n f) = eval x (orbit n f) := by
  rw [orbit_eval, orbit_eval]
  congr 1
  simp only [add_right_comm x (offset n k), eval_shift]
  exact Equiv.sum_comp (Equiv.addRight (rot n k)) (fun s => eval (x + node n s) f)

theorem orbit_bound (n : ℕ) (f : R) (ε : ℝ)
    (h : ∀ r : Point, ‖r‖ ≤ mesh n → ∀ x, |eval (x + r) f - eval x f| ≤ ε) (x : Point) :
    |eval x (orbit n f) - mean n (sample n f)| ≤ ε := by
  obtain ⟨k,hk⟩ := remainder n x
  let r := x - offset n k
  have he : eval x (orbit n f) = eval r (orbit n f) := by
    simpa only [r, sub_add_cancel] using orbit_period n f r k
  rw [he, orbit_eval, mean_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr (count_pos n))]
  calc
    _ ≤ (count n)⁻¹ * ∑ _ : Site n, ε := by
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun s _ => ?_)) (inv_nonneg.mpr (count_pos n).le)
      rw [add_comm]
      exact h r hk (node n s)
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site, ← mul_assoc,
        inv_mul_cancel₀ (count_pos n).ne', one_mul]

theorem Joint.variation {F : ℕ → R} {f : R} (hf : Joint F f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : Point, ‖r‖ ≤ mesh n →
      ∀ x : Point, |eval (x + r) (F n) - eval x (F n)| ≤ ε := by
  let P (n : ℕ) (r : Point) := ∀ x : Point, |eval (x+r) (F n) - eval x (F n)| ≤ ε
  have sel (n : ℕ) : ∃ r : Point, ‖r‖ ≤ mesh n ∧ (P n r → ∀ s, ‖s‖ ≤ mesh n → P n s) := by
    by_cases h : ∀ s, ‖s‖ ≤ mesh n → P n s
    · exact ⟨0, by rw [norm_zero]; exact (mesh_pos n).le, fun _ => h⟩
    push_neg at h
    obtain ⟨r, hr, hp⟩ := h
    exact ⟨r, hr, fun hpr => (hp hpr).elim⟩
  choose r hr hp using sel
  have ht := squeeze_zero_norm hr mesh_zero
  have hu := KernelControl.uniform_of_joint
    (F := fun n => TorusSpace.translate (r n) (F n) - F n) (f := f-f) ((hf.translate ht).sub hf)
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε he] with n hn
  apply hp n
  intro x
  simpa only [sub_self, map_zero, map_sub, eval_translate, dist_zero_left, Real.norm_eq_abs]
    using (hn x).le

/-- Normalized grid means converge for every jointly convergent family.
The family may include mesh-dependent centered differences and shifts. -/
theorem Joint.mean_limit {F : ℕ → R} {f : R} (hf : Joint F f) :
    Tendsto (fun n => mean n (sample n (F n))) atTop (𝓝 (avg f)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hf.variation (half_pos he),
    Metric.tendsto_nhds.mp (KernelControl.avg_of_joint hf) (ε/2) (half_pos he)] with n hv ha
  have h := KernelControl.mean_bound (f := 1) (fun x => by rw [map_one]; exact zero_le_one)
    avg_one (orbit n (F n)) (mean n (sample n (F n))) (ε/2) (fun x _ => orbit_bound n (F n) _ hv x)
  rw [mul_one, orbit_avg, abs_sub_comm] at h
  apply (dist_triangle _ (avg (F n)) _).trans_lt
  rw [Real.dist_eq]
  linarith

#print axioms orbit_avg
#print axioms orbit_eval
#print axioms orbit_period
#print axioms orbit_bound
#print axioms Joint.variation
#print axioms Joint.mean_limit

end ADM.SplitLimit
