import TorusQuadraticTestMoments
import TorusQuadraticTestStates

/-! # A nonzero weighted quadrature produces a neutral finite-shear transition -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Quadrature
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open TorusRead (balanced balanced_unit)
namespace Scale
variable (g : Fin 5)

theorem transition_of_nonscalar (A : ↥neutral →L[ℂ] ↥neutral)
    (h : ¬ ∀ n k : ℕ, n ≤ 4 → k ≤ 4 → ⟪atom g n,A (atom g k)⟫_ℂ =
      if n = k then ⟪atom g 0,A (atom g 0)⟫_ℂ else 0) :
    ∃ p q : ↥neutral, Tiny g p ∧ Tiny g q ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
      ⟪p,q⟫_ℂ = 0 ∧ ⟪p,A q⟫_ℂ ≠ 0 := by
  by_contra hn
  have kill (p q : ↥neutral) (hp : Tiny g p) (hq : Tiny g q) (hu : ‖p‖ = 1) (hv : ‖q‖ = 1)
      (ho : ⟪p,q⟫_ℂ = 0) : ⟪p,A q⟫_ℂ = 0 :=
    Classical.byContradiction fun hne => hn ⟨p,q,hp,hq,hu,hv,ho,hne⟩
  have off (n k : ℕ) (hn : n ≤ 4) (hk : k ≤ 4) (hne : n ≠ k) :
      ⟪atom g n,A (atom g k)⟫_ℂ = 0 :=
    kill _ _ (Or.inl ⟨n,hn,rfl⟩) (Or.inl ⟨k,hk,rfl⟩)
      (atom_unit _ _) (atom_unit _ _) (orthogonal g hne)
  apply h
  intro n k hn hk
  split
  · rename_i he
    subst k
    by_cases hz : n = 0
    · rw [hz]
    have unit (z : ℂ) (h : ‖z‖ = 1) :=
      balanced_unit (atom_unit g n) (atom_unit g 0) (orthogonal g hz) h
    have ha := kill _ _ (Or.inr ⟨n,hn,hz,1,Or.inl rfl,rfl⟩)
      (Or.inr ⟨n,hn,hz,-1,Or.inr rfl,rfl⟩)
      (unit 1 (by simp)) (unit (-1) (by simp)) (balanced_orthogonal g hz)
    rw [balanced_entry g A (off n 0 hn (by decide) hz) (off 0 n (by decide) hn (Ne.symm hz))] at ha
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp ha).resolve_right (by norm_num))
  exact off n k hn hk ‹n ≠ k›

end Scale

theorem scaleTest_transition (g : Fin 5) (A B : ℝ) (f : Labels → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (hi : ∀ i : I, Invariant (component i) f)
    (h : 0 < ∫ z, scaleTest A B (Y (.inl g) z) * f z ∂law AllMode) :
    ∃ p q : ↥neutral, Scale.Tiny g p ∧ Scale.Tiny g q ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
      ⟪p,q⟫_ℂ = 0 ∧ ⟪p,physical f hf hC hi q⟫_ℂ ≠ 0 := by
  apply Scale.transition_of_nonscalar
  intro he
  apply h.ne'
  refine Scale.scalar_zero A B (.inl g) f hf hC
    (r := ⟪Scale.atom g 0,physical f hf hC hi (Scale.atom g 0)⟫_ℂ) ?_
  intro n k hn hk
  rw [← physical_matrix f hf hC hi _ _ (Scale.allowed g n) (Scale.allowed g k)]
  exact he n k hn hk

#print axioms Scale.transition_of_nonscalar
#print axioms scaleTest_transition
end ADM.Quantum.AntiWick.Infinite.Quadrature
