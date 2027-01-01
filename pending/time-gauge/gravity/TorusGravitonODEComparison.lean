import TorusGravitonODERows

/-! # Stability of the infinite pair hierarchy with fixed-entry residual estimates -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open Fluct (Family Neighbors rateBound rateBound_pos one_le_rateBound)
open Fluct.Comparison (Small majorant majorant_mono majorant_small radius radius_pos
  radius_le_one)
open scoped Topology

variable {k T S : ℝ} {E R U : Family}

/-- Each induction step uses only the current residual and the five shorter estimates.
The time segment and binomial majorant are those of the single-mode comparison. -/
private theorem substitute (hE : Residual k T E)
    (hb : ∀ h : ℝ, 0 < h → ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖E h n m t‖ ≤ 2)
    (hs : Small E T S) (d n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ T → |x| ≤ S →
      ∀ t : ℝ, |t| ≤ T → |t-x| ≤ 1 →
      ‖E h n m t‖ ≤ ε + majorant (rateBound k T) (n+m) d |t-x| := by
  induction d generalizing n m ε with
  | zero =>
    filter_upwards [self_mem_nhdsWithin] with h hh
    intro x _ _ t ht _
    simpa [majorant] using (hb h hh n m t ht).trans (show 2 ≤ ε + 2 by linarith)
  | succ d ih =>
    let K := rateBound k T
    have hK : 0 < K := rateBound_pos k T
    let M := 2 + K * (↑(n+m : ℕ) + 1)
    have hM : 0 < M := by unfold M; positivity
    let δ := ε / M
    have hδ : 0 < δ := div_pos hε hM
    filter_upwards [hs n m δ hδ, hE n m δ hδ, ih n m δ hδ,
      ih (n+1) m δ hδ, ih (n-1) m δ hδ, ih n (m+1) δ hδ, ih n (m-1) δ hδ]
      with h hstart hr hnm hnp hnn hmp hmn
    intro x hx hxS t ht hxt
    have he : M * δ = ε := mul_div_cancel₀ ε hM.ne'
    refine (Fluct.Comparison.step hK.le (n+m) d hx ht hxt (hstart x hx hxS) ?_).trans
      (add_le_add he.le le_rfl)
    intro y hy hyx
    obtain ⟨z, hz, hz'⟩ := hr y hy
    let X := fun i j => E h i j y
    have local_bound (i j : ℕ) (hij : i+j ≤ n+m+1)
        (hu : ‖E h i j y‖ ≤ δ + majorant K (i+j) d |y-x|) :
        ‖X i j‖ ≤ δ + majorant K (n+m+1) d |y-x| :=
      hu.trans (add_le_add le_rfl (majorant_mono hK.le (abs_nonneg _) hij d))
    have hX : Neighbors X n m (δ + majorant K (n+m+1) d |y-x|) :=
      ⟨local_bound _ _ (by omega) (hnm x hx hxS y hy hyx),
       local_bound _ _ (by omega) (hnp x hx hxS y hy hyx),
       local_bound _ _ (by omega) (hnn x hx hxS y hy hyx),
       local_bound _ _ (by omega) (hmp x hx hxS y hy hyx),
       local_bound _ _ (by omega) (hmn x hx hxS y hy hyx)⟩
    exact ⟨z, hz, (norm_le_norm_sub_add z (rhs k y X n m)).trans
      (add_le_add hz' (rhs_bound hy hX))⟩

/-- Two bounded approximate solutions with vacuum initial data agree in the limit. -/
theorem Approx.compare (H : Approx k T R) (G : Approx k T U)
    (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ‖R h n m t - U h n m t‖ < ε := by
  let E : Family := fun h i j t => R h i j t - U h i j t
  have hE : Residual k T E := H.residual.sub G.residual
  have hb (h : ℝ) (hh : 0 < h) (i j : ℕ) (t : ℝ) (ht : |t| ≤ T) : ‖E h i j t‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (H.bound h hh i j t ht)
      (G.bound h hh i j t ht)).trans (by norm_num))
  let r := radius (rateBound k T)
  have hK := rateBound_pos k T
  have hr : 0 < r := radius_pos hK
  have hall (N : ℕ) : Small E T (N*r) := by
    induction N with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      intro i j η hη
      filter_upwards [self_mem_nhdsWithin] with h hh
      intro t _ ht
      unfold E
      rw [abs_nonpos_iff.mp ht, H.initial h hh, G.initial h hh, sub_self, norm_zero]
      exact hη.le
    | succ N ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      intro i j η hη
      obtain ⟨d, hd⟩ := majorant_small hK (i+j) (half_pos hη)
      filter_upwards [substitute hE hb ih d i j _ (half_pos hη)] with h hh
      intro t ht ht'
      have hc : ∃ x : ℝ, |x| ≤ T ∧ |x| ≤ N*r ∧ |t-x| ≤ r := by
        have hs : 0 ≤ (N:ℝ)*r := by positivity
        refine ⟨max (-(N*r)) (min (N*r) t), ?_⟩
        simp only [abs_le, max_def, min_def] at ht ht' ⊢
        split_ifs <;> grind
      obtain ⟨x, hx, hs, htx⟩ := hc
      have he := hh x hx hs t ht (htx.trans (radius_le_one (one_le_rateBound k T)))
      exact he.trans ((add_le_add le_rfl (hd _ (abs_nonneg _) htx)).trans (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_ge (T / r)
  filter_upwards [hall N n m _ (half_pos hε)] with h hh
  exact fun t ht => (hh t ht (ht.trans ((div_le_iff₀ hr).mp hN))).trans_lt (half_lt_self hε)

#print axioms Approx.compare

end ADM.Quantum.Osgood.Pair
