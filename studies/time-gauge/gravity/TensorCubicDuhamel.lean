import TensorCubicSchrodinger

/-! # An exact equivalence for the first-order three-wave Schrödinger equation -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable (T : Triple) {c : ℝ} {z : ℂ}

def background (c : ℝ) := separated (fun _ => 1) (vacuum c T.x) (vacuum c T.y) (vacuum c T.z)
def pulse (c : ℝ) (A : ℝ → ℂ) := separated A (first c T.x) (first c T.y) (first c T.z)
def cubic (x y w : ℝ) : ℂ := (x:ℂ)*y*w

theorem free_vacuum (hc : c ≠ 0) : free T c (background T c) = 0 := by
  funext t x y w
  rw [background, free_apply (ground_factor hc T.hx) (ground_factor hc T.hy)
    (ground_factor hc T.hz) (differentiableAt_const _) x y w]
  simp

theorem pulse_eq (c : ℝ) (A : ℝ → ℂ) (t x y w : ℝ) :
    pulse T c A t x y w = A t * (cubic x y w * background T c t x y w) := by
  unfold pulse cubic background separated first
  ring

theorem background_ne (hc : c ≠ 0) (t x y w : ℝ) :
    background T c t x y w ≠ 0 :=
  mul_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (vacuum_ne hc T.hx _ _)
    (vacuum_ne hc T.hy _ _)) (vacuum_ne hc T.hz _ _))

theorem pulse_free (hc : c ≠ 0) {A : ℝ → ℂ} {t : ℝ} (ha : DifferentiableAt ℝ A t)
    (x y w : ℝ) : free T c (pulse T c A) t x y w =
    Complex.I * (deriv A t + drift T c t * A t) * (cubic x y w * background T c t x y w) := by
  rw [pulse, free_apply (excited_factor hc T.hx) (excited_factor hc T.hy)
    (excited_factor hc T.hz) ha]
  unfold shift invVol first drift cubic background separated
  ring

def BornEquation (c : ℝ) (v : ℂ) (ψ : Wave3) :=
  (∀ x y w, Differentiable ℝ (fun t => ψ t x y w)) ∧
  ∀ t x y w, free T c ψ t x y w =
    -(size c t:ℂ) * v * (cubic x y w * background T c t x y w)

theorem born_iff (hc : c ≠ 0) {v : ℂ} {A : ℝ → ℂ} :
    BornEquation T c v (pulse T c A) ↔ Driven T c v A := by
  have bg (x y w : ℝ) : Differentiable ℝ (fun t => background T c t x y w) :=
    fun t => ((differentiableAt_const _).mul (((ground_factor hc T.hx).time t x).mul
      ((ground_factor hc T.hy).time t y) |>.mul ((ground_factor hc T.hz).time t w)))
  constructor
  · rintro ⟨hd,he⟩ t
    have h : DifferentiableAt ℝ A t := by
      have e : A = fun r => pulse T c A r 1 1 1 / background T c r 1 1 1 := by
        funext r
        rw [pulse_eq,eq_div_iff (background_ne T hc _ _ _ _)]
        simp [cubic]
      rw [e]
      exact (hd 1 1 1 t).div (bg 1 1 1 t) (background_ne T hc _ _ _ _)
    have e := he t 1 1 1
    rw [pulse_free T hc h] at e
    have k := mul_right_cancel₀ (mul_ne_zero (show cubic 1 1 1 ≠ 0 by simp [cubic])
      (background_ne T hc t 1 1 1)) e
    convert h.hasDerivAt using 1
    linear_combination Complex.I * k - (deriv A t + drift T c t * A t) * Complex.I_sq
  · intro ha
    refine ⟨fun x y w t => ?_,fun t x y w => ?_⟩
    · simp_rw [pulse_eq]
      exact (ha t).differentiableAt.mul ((bg x y w t).const_mul _)
    · rw [pulse_free T hc (ha t).differentiableAt,(ha t).deriv,sub_add_cancel,
        ← mul_assoc Complex.I (Complex.I * _) v,← mul_assoc Complex.I Complex.I,Complex.I_mul_I]
      ring

theorem actual_solution (hc : c ≠ 0) (v : ℂ) :
    BornEquation T c v (pulse T c (fun t => v * G T c t)) :=
  (born_iff T hc).mpr (selected T hc v)

#print axioms free_vacuum
#print axioms pulse_eq
#print axioms pulse_free
#print axioms born_iff
#print axioms actual_solution

end ADM.Quantum.HJ.TensorCubic
