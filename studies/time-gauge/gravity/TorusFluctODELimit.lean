import TorusFluctODEEvolution
import TorusFluctODEIteration

/-! # Uniform convergence of every fixed even-sector matrix element and its derivative -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

variable {a T : ℝ} {R S : Family}

theorem solution_approx (a T : ℝ) : Approx a T (fun _ => solution a) where
  bound _ _ n m t _ := solution_bound a n m t
  initial _ _ := solution_initial a
  residual := by
    intro n m ε hε
    exact Eventually.of_forall fun _ t _ =>
      ⟨_, solution_deriv a n m t, by rw [sub_self, norm_zero]; exact hε.le⟩

/-- Stability under independently vanishing defects, with common vacuum data. -/
theorem Approx.compare (H : Approx a T R) (G : Approx a T S)
    (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ‖R h n m t - S h n m t‖ ≤ ε := by
  refine Comparison.global (H.residual.sub G.residual) ?_ ?_ n m ε hε
  · intro h hh i j t ht
    exact (norm_sub_le _ _).trans ((add_le_add (H.bound h hh i j t ht)
      (G.bound h hh i j t ht)).trans (by norm_num))
  · intro h hh i j
    rw [H.initial h hh, G.initial h hh, sub_self]

theorem Approx.uniform (H : Approx a T R) (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ‖R h n m t - solution a n m t‖ ≤ ε :=
  H.compare (solution_approx a T) n m ε hε

theorem Approx.uniform_deriv (H : Approx a T R) (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∃ z : ℂ, HasDerivAt (R h n m) z t ∧
      ‖z - deriv (solution a n m) t‖ ≤ ε := by
  let L := rateBound a T * (↑(n+m : ℕ) + 1)
  have hL : 0 < L := mul_pos (rateBound_pos a T) (by positivity)
  let δ := ε / (1 + L)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [H.residual n m δ hδ, H.uniform n m δ hδ,
    H.uniform (n+1) m δ hδ, H.uniform (n-1) m δ hδ,
    H.uniform n (m+1) δ hδ, H.uniform n (m-1) δ hδ] with h hr hnm hnp hnn hmp hmn
  intro t ht
  obtain ⟨z, hz, hz'⟩ := hr t ht
  let X := fun i j => R h i j t
  let Y := fun i j => solution a i j t
  have hN : Neighbors (fun i j => X i j - Y i j) n m δ :=
    ⟨hnm t ht, hnp t ht, hnn t ht, hmp t ht, hmn t ht⟩
  have hb := rhs_bound (a := a) ht hN
  rw [rhs_sub] at hb
  refine ⟨z, hz, ?_⟩
  rw [(solution_deriv a n m t).deriv]
  calc
    ‖z - rhs a t Y n m‖ =
        ‖(z - rhs a t X n m) + (rhs a t X n m - rhs a t Y n m)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ δ + L * δ := (norm_add_le _ _).trans (add_le_add hz' hb)
    _ = (1+L) * δ := by ring
    _ = ε := mul_div_cancel₀ ε (by positivity : 1+L ≠ 0)

theorem Approx.tendstoUniformlyOn (H : Approx a T R) (n m : ℕ) :
    TendstoUniformlyOn (fun h => R h n m) (solution a n m) (𝓝[>] 0) (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [H.uniform n m (ε/2) (by positivity)] with h hh
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (hh t (abs_le.mpr ht)).trans_lt (by linarith)

theorem Approx.tendstoUniformlyOn_deriv (H : Approx a T R) (n m : ℕ) :
    TendstoUniformlyOn (fun h => deriv (R h n m)) (deriv (solution a n m))
      (𝓝[>] 0) (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [H.uniform_deriv n m (ε/2) (by positivity)] with h hh
  intro t ht
  obtain ⟨z, hz, hz'⟩ := hh t (abs_le.mpr ht)
  rw [dist_comm, dist_eq_norm, hz.deriv]
  exact hz'.trans_lt (by linarith)

/-- An exact solution in the bounded class is unique on the entire interval. -/
theorem solution_unique (F : ℕ → ℕ → ℝ → ℂ)
    (hb : ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖F n m t‖ ≤ 1)
    (hi : ∀ n m : ℕ, F n m 0 = if n = 0 ∧ m = 0 then 1 else 0)
    (hd : ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T →
      HasDerivAt (F n m) (rhs a t (fun i j => F i j t) n m) t)
    (n m : ℕ) (t : ℝ) (ht : |t| ≤ T) : F n m t = solution a n m t := by
  have H : Approx a T (fun _ => F) := by
    refine ⟨fun _ _ => hb, fun _ _ => hi, ?_⟩
    intro i j ε hε
    exact Eventually.of_forall fun _ u hu =>
      ⟨_, hd i j u hu, by rw [sub_self, norm_zero]; exact hε.le⟩
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨_, hh⟩ := (H.uniform n m (‖F n m t - solution a n m t‖ / 2)
    (half_pos hpos)).exists
  exact (not_le.mpr (half_lt_self hpos)) (hh t ht)

#print axioms solution_approx
#print axioms Approx.compare
#print axioms Approx.uniform
#print axioms Approx.uniform_deriv
#print axioms Approx.tendstoUniformlyOn
#print axioms Approx.tendstoUniformlyOn_deriv
#print axioms solution_unique

end ADM.Quantum.Osgood.Fluct
