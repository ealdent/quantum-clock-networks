import DustTaylor

/-! # Initial values classify the homogeneous formal solutions -/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustSeries Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ)
structure Solution (p : R → ℕ → Wave) : Prop where
  scale : ∀ (T : R) (r : ℝ) (n : ℕ), p (r • T) n = (r ^ n) • p T n
  normal : ∀ (T f : R) (n : ℕ) (z : Q),
    HasDerivAt (fun r : ℝ => (p (T + r • f) (n+1)).val z)
      ((DustSeries.act (push u Λ T f) (p T) n).val z) 0
  space : ∀ (T : R) (X : Vec R) (n : ℕ) (z : Q),
    HasDerivAt (fun r : ℝ => (p (T + r • chart.dir X T) n).val z)
      (-(spatial X (p T n)).val z) 0

theorem solution_history (p₀ : Wave) (h₀ : Invariant p₀) :
    Solution u Λ (fun T => history u Λ T p₀) where
  scale T := history_scale u Λ T p₀
  normal T := normal_equation u Λ T p₀ h₀
  space T := spatial_equation u Λ T p₀ h₀

variable {u Λ} {p : R → ℕ → Wave} (h : Solution u Λ p)
include h

theorem Solution.initial (T : R) : p T 0 = p 0 0 := by
  simpa using (h.scale T 0 0).symm

theorem Solution.invariant : Invariant (p 0 0) := by
  intro X
  apply sample_separates
  intro z
  have e := h.space 0 X 0 z
  simp only [h.initial] at e
  have a := e.unique (hasDerivAt_const (0 : ℝ) ((p 0 0).val z))
  rw [map_zero]
  exact neg_eq_zero.mp a

theorem Solution.radial_eq (T : R) :
    DustSeries.deriv (p T) = DustSeries.act (push u Λ T T) (p T) := by
  funext n
  apply sample_separates
  intro z
  have e : (fun r : ℝ => (p (T + r • T) (n+1)).val z) =
      fun r : ℝ => ((1+r)^(n+1)) • ((p T (n+1)).val z) := by
    funext r
    rw [show T + r • T = (1+r) • T by rw [add_smul, one_smul], h.scale]
    rfl
  have a := h.normal T T n z
  rw [e] at a
  have b := (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow (n+1)).smul_const ((p T (n+1)).val z)
  simpa only [zero_add, add_zero, one_pow, mul_one, Nat.cast_add, Nat.cast_one] using
    b.unique a

theorem Solution.classify (T : R) : p T = history u Λ T (p 0 0) :=
  radial_unique u Λ T _ (h.initial T) (h.radial_eq T)

#print axioms solution_history
#print axioms Solution.invariant
#print axioms Solution.radial_eq
#print axioms Solution.classify
end ADM.Quantum.Dust
