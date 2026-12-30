import TorusFluctODESegment

/-!
# Uniform propagation of small errors

All intersections of eventual estimates occur at finite recursion depth.
The centre of each short segment may vary with the endpoint.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

namespace Comparison

variable {a T S : ℝ} {E : Family}

/-- Uniform smallness at every fixed pair of indices on the part of `[-T,T]`
within distance `S` of zero. -/
def Small (E : Family) (T S : ℝ) : Prop :=
  ∀ n m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ x : ℝ, |x| ≤ T → |x| ≤ S → ‖E h n m x‖ ≤ ε

theorem substitute (hE : Residual a T E)
    (hbound : ∀ h : ℝ, 0 < h → ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖E h n m t‖ ≤ 2)
    (hS : Small E T S) (k n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ T → |x| ≤ S →
      ∀ t : ℝ, |t| ≤ T → |t-x| ≤ 1 →
      ‖E h n m t‖ ≤ ε + majorant (rateBound a T) (n+m) k |t-x| := by
  induction k generalizing n m ε with
  | zero =>
    filter_upwards [self_mem_nhdsWithin] with h hh
    intro x _ _ t ht _
    simpa [majorant] using (hbound h hh n m t ht).trans (show 2 ≤ ε + 2 by linarith)
  | succ k ih =>
    let K := rateBound a T
    have hK : 0 < K := rateBound_pos a T
    let M := 2 + K * (↑(n+m : ℕ) + 1)
    have hM : 0 < M := by unfold M; positivity
    let δ := ε / M
    have hδ : 0 < δ := div_pos hε hM
    filter_upwards [hS n m δ hδ, hE n m δ hδ,
      ih n m δ hδ, ih (n+1) m δ hδ, ih (n-1) m δ hδ,
      ih n (m+1) δ hδ, ih n (m-1) δ hδ] with h hstart hr hnm hnp hnn hmp hmn
    intro x hx hs t ht hxt
    have h0 := hstart x hx hs
    have he : M * δ = ε := mul_div_cancel₀ ε hM.ne'
    refine (step hK.le (n+m) k hx ht hxt h0 ?_).trans (add_le_add he.le le_rfl)
    intro y hy hyx
    obtain ⟨z, hz, hz'⟩ := hr y hy
    let X := fun i j => E h i j y
    have local_bound (i j : ℕ) (hij : i+j ≤ n+m+1)
        (hu : ‖E h i j y‖ ≤ δ + majorant K (i+j) k |y-x|) :
        ‖X i j‖ ≤ δ + majorant K (n+m+1) k |y-x| :=
      hu.trans (add_le_add le_rfl (majorant_mono hK.le (abs_nonneg _) hij k))
    have hX : Neighbors X n m (δ + majorant K (n+m+1) k |y-x|) :=
      ⟨local_bound _ _ (by omega) (hnm x hx hs y hy hyx),
       local_bound _ _ (by omega) (hnp x hx hs y hy hyx),
       local_bound _ _ (by omega) (hnn x hx hs y hy hyx),
       local_bound _ _ (by omega) (hmp x hx hs y hy hyx),
       local_bound _ _ (by omega) (hmn x hx hs y hy hyx)⟩
    refine ⟨z, hz, ?_⟩
    exact (norm_le_norm_sub_add z (rhs a y X n m)).trans
      (add_le_add hz' (rhs_bound hy hX))

private theorem centre {r t : ℝ} (hS : 0 ≤ S) (hr : 0 ≤ r)
    (ht : |t| ≤ T) (ht' : |t| ≤ S+r) :
    ∃ x : ℝ, |x| ≤ T ∧ |x| ≤ S ∧ |t-x| ≤ r := by
  rcases le_total |t| S with h|h
  · exact ⟨t, ht, h, by simpa using hr⟩
  rcases le_total 0 t with ht0|ht0
  · refine ⟨S, by rw [abs_of_nonneg hS]; exact h.trans ht,
      (abs_of_nonneg hS).le, ?_⟩
    rw [abs_of_nonneg ht0] at h ht'
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · refine ⟨-S, by rw [abs_neg, abs_of_nonneg hS]; exact h.trans ht,
      by rw [abs_neg, abs_of_nonneg hS], ?_⟩
    rw [abs_of_nonpos ht0] at h ht'
    rw [abs_of_nonpos (by linarith : t - -S ≤ 0)]
    linarith

theorem extend (hE : Residual a T E)
    (hbound : ∀ h : ℝ, 0 < h → ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖E h n m t‖ ≤ 2)
    (hS : 0 ≤ S) (hsmall : Small E T S) : Small E T (S + radius (rateBound a T)) := by
  intro n m ε hε
  have hK := rateBound_pos a T
  have hε' : 0 < ε/2 := by positivity
  obtain ⟨k, hk⟩ := majorant_small hK (n+m) hε'
  filter_upwards [substitute hE hbound hsmall k n m (ε/2) hε'] with h hh
  intro t ht ht'
  obtain ⟨x, hx, hs, hr⟩ := centre hS (radius_pos hK).le ht ht'
  have he := hh x hx hs t ht (hr.trans (radius_le_one (one_le_rateBound a T)))
  exact he.trans ((add_le_add le_rfl (hk _ (abs_nonneg _) hr)).trans (by linarith))

theorem global (hE : Residual a T E)
    (hbound : ∀ h : ℝ, 0 < h → ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ T → ‖E h n m t‖ ≤ 2)
    (hzero : ∀ h : ℝ, 0 < h → ∀ n m : ℕ, E h n m 0 = 0)
    (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ‖E h n m t‖ ≤ ε := by
  let r := radius (rateBound a T)
  have hr : 0 < r := radius_pos (rateBound_pos a T)
  have hall (N : ℕ) : Small E T (N*r) := by
    induction N with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      intro i j η hη
      filter_upwards [self_mem_nhdsWithin] with h hh
      intro t _ ht
      have he := abs_nonpos_iff.mp ht
      rw [he, hzero h hh, norm_zero]
      exact hη.le
    | succ N ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact extend hE hbound (by positivity) ih
  obtain ⟨N, hN⟩ := exists_nat_ge (T / r)
  filter_upwards [hall N n m ε hε] with h hh
  exact fun t ht => hh t ht (ht.trans ((div_le_iff₀ hr).mp hN))

#print axioms substitute
#print axioms extend
#print axioms global

end Comparison

end ADM.Quantum.Osgood.Fluct
