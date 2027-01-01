import TorusGravitonODEExact
import TorusGravitonODEComparison

/-! # Uniform convergence of pair entries and their ordinary time derivatives -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open Fluct (Family Neighbors rateBound rateBound_pos)
open scoped Topology

variable {k T : ℝ} {R : Family}

/-- For each fixed pair of indices, the whole time window shares one threshold in `h`. -/
theorem Approx.uniform (H : Approx k T R) {v : ℝ → ℂ} (hv : Squeeze k v)
    (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ‖R h n m t - solution v n m t‖ < ε :=
  H.compare (solution_approx hv T) n m ε hε

theorem Approx.uniform_deriv (H : Approx k T R) {v : ℝ → ℂ} (hv : Squeeze k v)
    (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∃ z : ℂ, HasDerivAt (R h n m) z t ∧
      ‖z - deriv (solution v n m) t‖ < ε := by
  let L := rateBound k T * (↑(n+m : ℕ) + 1)
  have hL : 0 < L := mul_pos (rateBound_pos k T) (by positivity)
  let δ := ε / (1 + L)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [H.residual n m _ (half_pos hδ), H.uniform hv n m δ hδ,
    H.uniform hv (n+1) m δ hδ, H.uniform hv (n-1) m δ hδ,
    H.uniform hv n (m+1) δ hδ, H.uniform hv n (m-1) δ hδ] with h hr hnm hnp hnn hmp hmn
  intro t ht
  obtain ⟨z, hz, hz'⟩ := hr t ht
  let X := fun i j => R h i j t
  let Y := fun i j => solution v i j t
  have hN : Neighbors (fun i j => X i j - Y i j) n m δ :=
    ⟨(hnm t ht).le, (hnp t ht).le, (hnn t ht).le, (hmp t ht).le, (hmn t ht).le⟩
  have hb := rhs_bound (k := k) ht hN
  rw [rhs_sub] at hb
  refine ⟨z, hz, ?_⟩
  rw [(solution_deriv hv n m t).deriv]
  calc
    ‖z - rhs k t Y n m‖ ≤ ‖z - rhs k t X n m‖ + ‖rhs k t X n m - rhs k t Y n m‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < δ + L * δ := add_lt_add_of_lt_of_le (hz'.trans_lt (half_lt_self hδ)) hb
    _ = (1+L) * δ := by ring
    _ = ε := mul_div_cancel₀ ε (by positivity : 1+L ≠ 0)

theorem Approx.tendstoUniformlyOn (H : Approx k T R) {v : ℝ → ℂ} (hv : Squeeze k v)
    (n m : ℕ) :
    TendstoUniformlyOn (fun h => R h n m) (solution v n m) (𝓝[>] 0) (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [H.uniform hv n m ε hε] with h hh
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact hh t (abs_le.mpr ht)

theorem Approx.tendstoUniformlyOn_deriv (H : Approx k T R) {v : ℝ → ℂ} (hv : Squeeze k v)
    (n m : ℕ) :
    TendstoUniformlyOn (fun h => deriv (R h n m)) (deriv (solution v n m))
      (𝓝[>] 0) (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [H.uniform_deriv hv n m ε hε] with h hh
  intro t ht
  obtain ⟨z, hz, he⟩ := hh t (abs_le.mpr ht)
  rw [dist_comm, dist_eq_norm, hz.deriv]
  exact he

/-- An exact solution bounded entrywise by one is uniquely determined by vacuum data. -/
theorem solution_unique {v : ℝ → ℂ} (hv : Squeeze k v) (F : ℕ → ℕ → ℝ → ℂ)
    (hb : ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖F n m t‖ ≤ 1)
    (hi : ∀ n m : ℕ, F n m 0 = if n = 0 ∧ m = 0 then 1 else 0)
    (hd : ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T →
      HasDerivAt (F n m) (rhs k t (fun i j => F i j t) n m) t)
    (n m : ℕ) (t : ℝ) (ht : |t| ≤ T) : F n m t = solution v n m t := by
  have H : Approx k T (fun _ => F) := by
    refine ⟨fun _ _ => hb, fun _ _ => hi, ?_⟩
    intro i j ε hε
    exact Eventually.of_forall fun _ u hu =>
      ⟨_, hd i j u hu, by rw [sub_self, norm_zero]; exact hε.le⟩
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨_, hh⟩ := (H.uniform hv n m _ hpos).exists
  exact (lt_irrefl _) (hh t ht)

#print axioms Approx.uniform
#print axioms Approx.uniform_deriv
#print axioms Approx.tendstoUniformlyOn
#print axioms Approx.tendstoUniformlyOn_deriv
#print axioms solution_unique

end ADM.Quantum.Osgood.Pair
