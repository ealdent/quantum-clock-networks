import OscillatorApproxTests

/-! # Uniform weak generator and derivative convergence -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Only the two unbounded operations are paired against a fixed test.
Both the value and the full constraint residual converge in norm. -/
structure WeakError (m c : ℝ) (q : P) (Ψ : R → Space) (F : R → P) (σ r : R) (ε : ℝ)
    : Prop extends Fit m c Ψ F σ r ε where
  first : ‖tested q (fun τ => embed (F τ)) σ r - tested q Ψ σ r‖ < ε
  action : ‖actionError m q Ψ F σ r‖ < ε

variable {m c : ℝ} {Ψ : R → Space} {W : Submodule ℝ R}

/-- Uniform control including values, residuals and all fixed matrix elements. -/
theorem Converges.weak {ι : Type} {l : Filter ι} {A : ι → R → P}
    (h : Converges l A m c Ψ W) (u : Solution m c Ψ)
    (ha : ∀ i, Section (A i)) (q : P) (K : Band) (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x : Sample K M, x.σ ∈ W → x.r ∈ W → WeakError m c q Ψ (A i) x.σ x.r ε := by
  obtain ⟨B,hb,b⟩ := generator_bound m q K M
  let a := ‖Complex.I / (c:ℂ)‖
  have hp : 0 ≤ a := norm_nonneg _
  let C := a*(‖embed q‖+B)
  have cp : 0 ≤ C := by unfold C; positivity
  let δ := ε / (1+B+C)
  have dp : 0 < δ := by unfold δ; positivity
  have scale : δ + B*δ + C*δ = ε := by
    rw [show δ+B*δ+C*δ = (1+B+C)*δ by ring]
    exact mul_div_cancel₀ _ (by positivity)
  have bp : 0 < B*δ := mul_pos hb dp
  have cp' : 0 ≤ C*δ := mul_nonneg cp dp.le
  filter_upwards [h K M δ dp] with i hi x hσ hr
  have e := hi x hσ hr
  have act : ‖actionError m q Ψ (A i) x.σ x.r‖ ≤ B*δ :=
    (action_error m q Ψ (A i) x.σ x.r).trans
      (mul_le_mul (b x) e.value.le (norm_nonneg _) hb.le)
  refine ⟨e.mono (by linarith),?_,act.trans_lt (by linarith)⟩
  apply (tested_error u (ha i) x.positive x.r q).trans_lt
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left e.equation.le (norm_nonneg (embed q))) act) hp).trans_lt
  rw [←add_mul,←mul_assoc]
  change C*δ < ε
  linarith

/-- For any initial vector in the completion, one family of admissible
polynomial approximants suffices for every finite span and every core test. -/
theorem graph_weak (u : Solution m c Ψ) (W : Submodule ℝ R) [FiniteDimensional ℝ W]
    (q : P) (K : Band) (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in refinement, ∀ x : Sample K M, x.σ ∈ W → x.r ∈ W →
      WeakError m c q Ψ (Hilbert.family u i) x.σ x.r ε :=
  (Hilbert.net u W).weak u (Hilbert.section_mem u) q K M ε he

#print axioms Converges.weak
#print axioms graph_weak
end ADM.Quantum.HalfFock.Oscillator.Approx
