import OscillatorProfileWeak

/-! # Path independence and weak uniqueness over the positive cone -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {m c : ℝ} {Ψ : R → Space}

theorem Solution.conserved (u : Solution m c Ψ) (σ₀ : R) {σ : R}
    (h : Positive σ) (r : R) (p : P) :
    HasDerivAt (fun t : ℝ =>
      ⟪state m c σ₀ (σ + t • r) (embed p),Ψ (σ + t • r)⟫_ℂ) 0 0 := by
  let q := onCore m c σ₀ σ p
  have d := state_derivative m c σ₀ h r p
  have e := u.weak σ h r q
  have a := (u.weak σ h r (generator m (rate r σ) q)).continuousAt
  have z : state m c σ₀ (σ + (0:ℝ) • r) (embed p) = embed q := by
    rw [zero_smul,add_zero,state_core]
  have g := moving_test (v := fun t => Ψ (σ + t • r)) d (u.bounded σ h r)
    (by simp only [inner_smul_left]; exact continuousAt_const.mul a)
    (by rw [z]; exact e)
  simp only [zero_smul,add_zero,inner_smul_left,map_div₀,map_neg,Complex.conj_I,
    neg_neg,Complex.conj_ofReal,neg_div,neg_mul,add_neg_cancel,q] at g
  exact g

theorem positive_segment {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : Positive (σ₀ + s • (σ - σ₀)) := by
  intro x
  rw [map_add,map_smul,map_sub,smul_eq_mul]
  rcases hs.1.eq_or_lt with he|he
  · rw [←he,zero_mul,add_zero]
    exact h₀ x
  nlinarith only [mul_pos he (h x),
    mul_nonneg (sub_nonneg.mpr hs.2) (h₀ x).le]

private theorem constancy {W : R → ℂ}
    (d : ∀ σ, Positive σ → ∀ r : R, HasDerivAt (fun t : ℝ => W (σ + t • r)) 0 0)
    {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ) : W σ = W σ₀ := by
  let F (t : ℝ) := W (σ₀ + t • (σ - σ₀))
  have a (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F 0 s := by
    have b := d _ (positive_segment h₀ h hs) (σ - σ₀)
    rw [hasDerivAt_iff_tendsto_slope_zero] at b ⊢
    simpa only [F,zero_add,add_smul,add_assoc,zero_smul,add_zero] using b
  have e := constant_of_has_deriv_right_zero (f := F)
    (fun t ht => (a t ht).continuousAt.continuousWithinAt)
    (fun t ht => (a t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
    1 (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [F,one_smul,add_sub_cancel,zero_smul,add_zero] using e

/-- The local equations force a single global Hilbert vector as initial data,
with no norm differentiability assumption on a putative weak solution. -/
theorem Solution.propagate (u : Solution m c Ψ) {σ₀ σ : R} (h₀ : Positive σ₀)
    (h : Positive σ) : Ψ σ = state m c σ₀ σ (Ψ σ₀) := by
  have e : state m c σ σ₀ (Ψ σ) = Ψ σ₀ := by
    apply test_ext
    intro p
    have a := constancy (W := fun τ => ⟪state m c σ₀ τ (embed p),Ψ τ⟫_ℂ)
      (fun _ hτ r => u.conserved σ₀ hτ r p) h₀ h
    dsimp only at a
    rw [state_self,state_move] at a
    exact a
  rw [←e,state_chain,state_self]

theorem Solution.unique {Φ : R → Space} (u : Solution m c Ψ) (v : Solution m c Φ)
    {σ₀ : R} (h₀ : Positive σ₀) (e : Ψ σ₀ = Φ σ₀) {σ : R} (h : Positive σ) :
    Ψ σ = Φ σ := by
  rw [u.propagate h₀ h,v.propagate h₀ h,e]

theorem Solution.norm (u : Solution m c Ψ) {σ₀ σ : R} (h₀ : Positive σ₀)
    (h : Positive σ) : ‖Ψ σ‖ = ‖Ψ σ₀‖ := by
  rw [u.propagate h₀ h,state_norm]

theorem Solution.strong (u : Solution m c Ψ) {F : ℝ → R} {f : R} (h : Variation F f)
    (e : Positive (F 0)) : ContinuousAt (fun t => Ψ (F t)) 0 := by
  apply (state_strong m c (F 0) h e (Ψ (F 0))).congr
  filter_upwards [h.positive e] with t ht
  exact (u.propagate e ht).symm

#print axioms Solution.conserved
#print axioms Solution.propagate
#print axioms Solution.unique
#print axioms Solution.norm
#print axioms Solution.strong
end ADM.Quantum.HalfFock.Oscillator.Profile
