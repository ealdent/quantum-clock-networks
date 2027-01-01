import OscillatorProfileLog

/-! # Conditional states between two positive local clock readings -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- The Schrödinger propagator is the inverse of the positive Heisenberg phase. -/
def state (m c : ℝ) (σ₀ σ : R) : Unitary := evolve m (-elapsed c σ₀ σ)

def onCore (m c : ℝ) (σ₀ σ : R) : Module.End ℂ P := spin (m • -elapsed c σ₀ σ)

theorem state_core (m c : ℝ) (σ₀ σ : R) (p : P) :
    state m c σ₀ σ (embed p) = embed (onCore m c σ₀ σ p) := evolve_embed _ _ _

theorem state_self (m c : ℝ) (σ : R) (ψ : Space) : state m c σ σ ψ = ψ := by
  rw [state,elapsed_self,neg_zero,evolve_zero]

theorem state_chain (m c : ℝ) (σ₀ σ τ : R) (ψ : Space) :
    state m c σ τ (state m c σ₀ σ ψ) = state m c σ₀ τ ψ := by
  rw [state,state,state,evolve_add,add_comm,←neg_add,elapsed_chain]

theorem state_norm (m c : ℝ) (σ₀ σ : R) (ψ : Space) : ‖state m c σ₀ σ ψ‖ = ‖ψ‖ :=
  (state m c σ₀ σ).norm_map ψ

theorem state_move (m c : ℝ) (σ₀ σ : R) (ψ ϕ : Space) :
    ⟪state m c σ₀ σ ψ,ϕ⟫_ℂ = ⟪ψ,state m c σ σ₀ ϕ⟫_ℂ := by
  rw [state,state,evolve_move,elapsed_reverse c σ₀ σ]

theorem onCore_generator (m c : ℝ) (σ₀ σ L : R) (p : P) :
    onCore m c σ₀ σ (generator m L p) = generator m L (onCore m c σ₀ σ p) :=
  spin_generator _ _ _ _

theorem state_strong (m c : ℝ) (σ₀ : R) {F : ℝ → R} {f : R}
    (h : Variation F f) (e : Positive (F 0)) (ψ : Space) :
    ContinuousAt (fun t => state m c σ₀ (F t) ψ) 0 :=
  evolve_strong m (variation_clock c σ₀ h e).neg ψ

private theorem step (m c : ℝ) {A B : ℝ → R} {l : R}
    (h : Variation (fun t => elapsed c (A t) (B t)) (c⁻¹ • l)) (p : P) :
    HasDerivAt (fun t => state m c (A t) (B t) (embed p))
      ((-Complex.I / (c:ℂ)) • embed (generator m l (onCore m c (A 0) (B 0) p))) 0 := by
  have e := evolve_variation m h.neg p
  rw [←neg_smul,generator_smul,map_smul,map_smul,evolve_embed m _ (generator m l p),
    spin_generator,smul_smul,Complex.ofReal_neg,Complex.ofReal_inv,mul_neg,
    ←neg_mul,←div_eq_mul_inv] at e
  exact e

theorem state_pair_derivative (m c : ℝ) {F G : ℝ → R} {f g : R}
    (h : Variation F f) (k : Variation G g) (e : Positive (F 0)) (d : Positive (G 0))
    (p : P) :
    HasDerivAt (fun t => state m c (F t) (G t) (embed p))
      ((-Complex.I / (c:ℂ)) • embed (generator m (rate g (G 0) - rate f (F 0))
        (onCore m c (F 0) (G 0) p))) 0 :=
  step m c (variation_elapsed c h k e d) p

theorem state_variation (m c : ℝ) (σ₀ : R) {F : ℝ → R} {f : R}
    (h : Variation F f) (e : Positive (F 0)) (p : P) :
    HasDerivAt (fun t => state m c σ₀ (F t) (embed p))
      ((-Complex.I / (c:ℂ)) • embed (generator m (rate f (F 0))
        (onCore m c σ₀ (F 0) p))) 0 :=
  step m c (A := fun _ => σ₀) (variation_clock c σ₀ h e) p

theorem state_derivative (m c : ℝ) (σ₀ : R) {σ : R} (h : Positive σ) (r : R) (p : P) :
    HasDerivAt (fun t : ℝ => state m c σ₀ (σ + t • r) (embed p))
      ((-Complex.I / (c:ℂ)) • embed (generator m (rate r σ) (onCore m c σ₀ σ p))) 0 := by
  simpa only [zero_smul,add_zero] using
    state_variation m c σ₀ (Variation.line σ r) (by simpa using h) p

/-- The derivative is in Hilbert norm, evaluated at the actual transported
core vector. Nonzero clock speed is essential in the unsolved equation. -/
theorem state_equation (m : ℝ) {c : ℝ} (hc : c ≠ 0) (σ₀ : R) {σ : R}
    (h : Positive σ) (r : R) (p : P) :
    (-Complex.I * (c:ℂ)) • _root_.deriv
      (fun t : ℝ => state m c σ₀ (σ + t • r) (embed p)) 0 +
      embed (generator m (rate r σ) (onCore m c σ₀ σ p)) = 0 := by
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  rw [(state_derivative m c σ₀ h r p).deriv,smul_smul,
    show -Complex.I * (c:ℂ) * (-Complex.I / (c:ℂ)) = -1 by
      field_simp
      simp,
    neg_one_smul,neg_add_cancel]

#print axioms state_chain
#print axioms state_norm
#print axioms state_pair_derivative
#print axioms state_derivative
#print axioms state_equation
end ADM.Quantum.HalfFock.Oscillator.Profile
