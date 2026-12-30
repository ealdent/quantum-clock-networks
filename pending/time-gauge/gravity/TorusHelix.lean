import TorusHelixExpansion

/-! # Nonconstant periodic metrics solving the full Einstein equations in the atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

/-- A flat initial slice with arbitrarily small nonzero TT momentum.
The result holds for all spatial points and all normalized atlas gauges.
On the forward half-interval the negative spatial scalar curvature gives a
strict reading even if the observation point depends arbitrarily on time. -/
theorem exists_einstein (u : Atlas s c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p ε : ℝ) (γ : ℝ → State), p ≠ 0 ∧ |p| < δ ∧ 0 < ε ∧
      γ 0 = (s,0,p • oscillation) ∧ u.Z (γ 0) ≠ 0 ∧
      ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) ∧ Noether.HamiltonOn u γ (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo (-ε) ε, (γ t).1 = s + t) ∧
      (∀ (b : Gauge u) (t : ℝ), t ∈ Ioo (-ε) ε → ∀ (x : Point) (v w : Homogeneous.Tangent),
        Spacetime.Geometry.ricci b γ t x v w =
          3*c^2/16 * Homogeneous.line b (γ t) x v w) ∧
      (∀ t ∈ Ioo 0 ε, (∃ i j : Fin 2, LatticeAtlas.coefficient (γ t).2.1.2 (ray,i,j) ≠ 0) ∧
        (∀ x : Point, eval x (g (u.z (γ t))).ric < 0)) ∧
      (∀ x : ℝ → Point, StrictMonoOn (fun t => -eval (x t) (g (u.z (γ t))).ric) (Ico 0 ε)) := by
  obtain ⟨p,ε,Y,hp,h⟩ := clock_exists u hδ
  have hk : lift (kick s p) = (s,0,p • oscillation) := by
    rw [lift_apply]
    simp [kick,put_apply]
  have hi := (h.prepared 0 h.start).ball
  rw [h.initial] at hi
  refine ⟨p,ε,lift ∘ Y,h.kick_ne,hp,h.pos,?_,?_,h.regular,h.full,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,h.initial,hk]
  · rw [Function.comp_apply,h.initial]
    exact shifted_ne h.kick_ne hi
  · exact fun _ ht => h.time ht
  · intro b t ht x v w
    rw [Function.comp_apply]
    exact h.spacetime b ht x v w
  · intro t ht
    simp only [Function.comp_apply]
    exact ⟨h.nonzero_mode ht,h.negative ht⟩
  · simp only [Function.comp_apply]
    exact h.intrinsic

#print axioms exists_einstein

end ADM.Quantum.TorusAtlas.Helix
