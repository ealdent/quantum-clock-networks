import OscillatorApproxVacuum

/-! # Absolute lapse bounds and fixed-reference spatial covariance -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {F G : R → P} {m c : ℝ} {σ : R} {v : Space}

theorem Section.deriv_add (h : Section F) (k : Section G) (σ r : R) :
    derivative (fun τ => F τ + G τ) σ r = derivative F σ r + derivative G σ r := by
  simp only [derivative,map_add]
  exact ((h.has_deriv σ r).add (k.has_deriv σ r)).deriv

theorem Section.deriv_smul (h : Section F) (σ r : R) (a : ℝ) :
    derivative F σ (a • r) = (a:ℂ) • derivative F σ r := by
  induction h with
  | atom p q =>
    rw [derivative_atom,derivative_atom,d_smul,←map_smul embed,smul_smul]
    rfl
  | add h k ih ik =>
    rw [h.deriv_add k,h.deriv_add k,ih,ik,smul_add]

theorem Section.residual_smul (h : Section F) (m c : ℝ) (hs : Profile.Positive σ)
    (r : R) (a : ℝ) :
    residual m c F σ (a • r) = (a:ℂ) • residual m c F σ r := by
  have k : rate (a • r) σ = a • rate r σ := by
    apply eval_ext
    intro x
    rw [rate_eval _ hs,map_smul,map_smul,rate_eval _ hs,smul_eq_mul,smul_eq_mul,mul_div_assoc]
  rw [residual,residual,k,generator_smul,map_smul,h.deriv_smul,smul_add,smul_comm]

def AbsoluteAt (m c : ℝ) (σ : R) (v : Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F, Section F ∧ ‖embed (F σ) - v‖ < ε ∧
    ∀ r, (∀ x, |eval x r| ≤ 1) → ‖residual m c F σ r‖ < ε

theorem AbsoluteAt.relative (a : AbsoluteAt m c σ v) (hs : Profile.Positive σ) :
    UniformAt m c σ v := by
  obtain ⟨B,hb⟩ := torus_bound σ
  have b : 0 < B := (abs_pos.mpr (hs 0).ne').trans_le (hb 0)
  intro ε he
  obtain ⟨F,h,e,k⟩ := a (min ε (ε/B)) (lt_min he (by positivity))
  refine ⟨F,h,e.trans_le (min_le_left _ _),fun L hL => ?_⟩
  have g (x : Point) : |eval x (B⁻¹ • (σ*L))| ≤ 1 := by
    rw [map_smul,map_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr b),inv_mul_le_iff₀ b,
      mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hL x)).trans (hb x)
  have d := (k _ g).trans_le (min_le_right _ _)
  rw [h.residual_smul m c hs,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr b),inv_mul_eq_div] at d
  exact (div_lt_div_iff_of_pos_right b).mp d

theorem absolute_iff (hm : m ≠ 0) (hs : Profile.Positive σ) :
    AbsoluteAt m c σ v ↔ ∃ z : ℂ, v = z • embed 1 := by
  refine ⟨fun a => (uniform_iff hm hs).mp (a.relative hs),?_⟩
  rintro ⟨z,rfl⟩ ε he
  refine ⟨fun _ => z • (1:P),Section.constant _,?_,fun r _ => ?_⟩
  · rw [map_smul,sub_self,norm_zero]; exact he
  · simp only [residual,derivative,_root_.deriv_const',map_smul,generator_vacuum,
      smul_zero,map_zero,add_zero,norm_zero]
    exact he

/-- The two restrictions agree on solutions because each separately
forces the vacuum. No moving reference was included in this spatial test. -/
theorem fixed_reference {Ψ : R → Space} (u : Solution m c Ψ)
    (hm : m ≠ 0) (hs : Profile.Positive σ) :
    AbsoluteAt m c σ (Ψ σ) ↔ CovariantAt Ψ σ := by
  rw [absolute_iff hm hs,←uniform_iff (c := c) hm hs,uniform_solution u hm hs,u.joint_iff hm hs]

#print axioms Section.residual_smul
#print axioms absolute_iff
#print axioms fixed_reference
end ADM.Quantum.HalfFock.Oscillator.Approx
