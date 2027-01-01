import DustDrift

/-! # A joint formal solution for every infinitesimal dust displacement

The initial wave can be any polynomial in the spatial kernel. Each
coefficient is an actual function on configurations, with ordinary
derivatives in every prescribed smooth clock direction.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustSeries Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ) (T : R) (p₀ : Wave) (h₀ : Invariant p₀)

include h₀ in
theorem consistency :
    Consistent (push u Λ T T) (push u Λ T) (slope u Λ T) (history u Λ T p₀)
      (fun f => change u Λ T f p₀) sample (direction T) where
  separate := sample_separates
  comm z f n k := by
    rw [bracket_sample, spatial_history u Λ T p₀ h₀, map_neg]
    rfl
  change z f n ψ := drift_sample u Λ T f n z ψ

include h₀ in
theorem all_directions (f : R) (n : ℕ) :
    change u Λ T f p₀ n = delay (DustSeries.act (push u Λ T f) (history u Λ T p₀)) n :=
  (consistency u Λ T p₀ h₀).flat (radial_deriv _ _) (fun _ => response_zero _ _ _)
    (fun _ => response_deriv _ _ _) n f

include h₀ in
theorem normal_equation (f : R) (n : ℕ) (z : Q) :
    HasDerivAt (fun r : ℝ => (history u Λ (T + r • f) p₀ (n+1)).val z)
      ((∑ i ∈ antidiagonal n, push u Λ T f i.1 (history u Λ T p₀ i.2) : Wave).val z) 0 := by
  have h := history_derivative u Λ T f p₀ (n+1) z
  rw [all_directions u Λ T p₀ h₀, delay] at h
  exact h

@[simp] theorem history_zero : history u Λ T p₀ 0 = p₀ := radial_zero _ _

theorem radial_unique {p : ℕ → Wave} (hp : p 0 = p₀)
    (h : DustSeries.deriv p = DustSeries.act (push u Λ T T) p) : p = history u Λ T p₀ := by
  apply evolve_unique _ _ _ hp
  rw [zero_add]
  exact h

include h₀ in
/-- The two equations on the same history. The constant term retains
the entire initial wave. -/
theorem dust_constraints :
    history u Λ T p₀ 0 = p₀ ∧
    (∀ (f : R) (n : ℕ) (z : Q),
      HasDerivAt (fun r : ℝ => (history u Λ (T + r • f) p₀ (n+1)).val z)
        ((DustSeries.act (push u Λ T f) (history u Λ T p₀) n).val z) 0) ∧
    (∀ (X : Vec R) (n : ℕ) (z : Q),
      HasDerivAt (fun r : ℝ => (history u Λ (T + r • chart.dir X T) p₀ n).val z)
        (-(spatial X (history u Λ T p₀ n)).val z) 0) :=
  ⟨history_zero _ _ _ _, normal_equation u Λ T p₀ h₀, spatial_equation u Λ T p₀ h₀⟩

#print axioms consistency
#print axioms all_directions
#print axioms normal_equation
#print axioms radial_unique
#print axioms dust_constraints
end ADM.Quantum.Dust
