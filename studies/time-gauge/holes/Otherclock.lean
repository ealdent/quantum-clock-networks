import Everyinside

/- **Inside of a black hole the other size of space labels the moments as well as the sphere does.**

`Everyinside.kept` follows a story from one size of the sphere to the next. Here the two sizes of space are exchanged. A story for the unit `q` with `s` as the label is a story for the unit `1 / q` with `c` as the label (`course_other`). So `kept` itself gives: the amplitude taken over `s` at a fixed `c` is the same at every `c` (`kept_other`). The theorem does not prefer the size of the sphere.

What this does not show. That a solution in the sense of `Timeless` also has the slope in `s` first. This is a hypothesis of `kept_other`. -/
namespace Otherclock
open scoped InnerProductSpace
open MeasureTheory Set ContinuousLinearMap Anyinside Everyinside

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem beat_other (κ : ℝ) {q : ℝ} (q0 : q ≠ 0) (s c : ℝ) : beat κ q⁻¹ c s = beat κ q s c := by
  unfold beat
  congr 2
  field_simp
  ring

/-- The story with the two sizes exchanged is a story for the unit `1 / q`. -/
theorem course_other {q : ℝ} (q0 : q ≠ 0) {h : ℝ → ℝ → W →L[ℂ] W} {φ φc φs φcs : ℝ → ℝ → W} (co : Course q h φ φc φs φcs) :
    Course q⁻¹ (fun c s => h s c) (fun c s => φ s c) (fun c s => φs s c) (fun c s => φc s c) (fun c s => φcs s c) where
  whole := co.whole.comp continuous_swap
  wholec := co.wholes.comp continuous_swap
  wholes := co.wholec.comp continuous_swap
  wholecs := co.wholecs.comp continuous_swap
  inc := fun c s => co.ins s c
  ins := fun c s => co.inc s c
  incs := fun c s => mixed co.wholecs co.wholec co.inc co.ins co.incs s c
  law := fun c s => by
    have e : φs s c = -(Complex.I • q • h s c (φ s c)) - q ^ 2 • φc s c := eq_sub_of_add_eq (co.law s c)
    have a : q⁻¹ ^ 2 * q ^ 2 = 1 := by field_simp
    have b : q⁻¹ ^ 2 * q = q⁻¹ := by field_simp
    show φc s c + q⁻¹ ^ 2 • φs s c = -(Complex.I • q⁻¹ • h s c (φ s c))
    rw [e, smul_sub, smul_neg, smul_smul, smul_comm (q⁻¹ ^ 2) Complex.I, smul_smul, a, b, one_smul]
    abel

omit [CompleteSpace W] in
theorem tale_other (κ : ℝ) {q : ℝ} (q0 : q ≠ 0) (φ : ℝ → ℝ → W) (s c : ℝ) : tale κ q⁻¹ (fun c s => φ s c) c s = tale κ q φ s c := by
  unfold tale
  rw [beat_other κ q0]

/-- **The same theorem with `c` as the clock.** `Ψ` solves the same equation, written with the slope `F` in `s` first. The amplitude to find the story, taken over the sizes `s` of the sphere at a fixed `c`, is the same at `c = 0` and at `c = C`. `h` and the story are any functions, so `c` may be counted from any value. -/
theorem kept_other {κ q C s₀ s₁ : ℝ} (κ0 : 0 < κ) (C0 : 0 ≤ C) (s01 : s₀ ≤ s₁) (q0 : q ≠ 0) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2)
    (self : ∀ c ∈ Ioo 0 C, ∀ s ∈ Ioo s₀ s₁, adjoint (h s c) = h s c)
    {φ φc φs φcs Ψ F : ℝ → ℝ → W} (co : Course q h φ φc φs φcs) (so : Timeless κ (fun c s => h s c) C s₀ s₁ (fun c s => Ψ s c) (fun c s => F s c))
    (e₀ : ∀ c ∈ Icc 0 C, φ s₀ c = 0 ∧ φc s₀ c = 0) (e₁ : ∀ c ∈ Icc 0 C, φ s₁ c = 0 ∧ φc s₁ c = 0) :
    ‖(∫ s in s₀..s₁, ⟪tale κ q φ s C, Ψ s C⟫_ℂ) - ∫ s in s₀..s₁, ⟪tale κ q φ s 0, Ψ s 0⟫_ℂ‖ ≤
      |q⁻¹| / κ * ((∫ c in (0 : ℝ)..C, ∫ s in s₀..s₁, ‖φcs s c‖ * ‖Ψ s c‖) + (∫ s in s₀..s₁, ‖φs s C‖ * ‖Ψ s C‖) + ∫ s in s₀..s₁, ‖φs s 0‖ * ‖Ψ s 0‖) := by
  have hc' : Continuous fun p : ℝ × ℝ => h p.2 p.1 := hc.comp continuous_swap
  have k := kept (h := fun c s => h s c) (φ := fun c s => φ s c) (Ψ := fun c s => Ψ s c) (G := fun c s => F s c) κ0 C0 s01 (inv_ne_zero q0) hc' self (course_other q0 co) so e₀ e₁
  simp only [found, tale_other κ q0] at k
  exact k

#print axioms beat_other
#print axioms course_other
#print axioms tale_other
#print axioms kept_other
end Otherclock
