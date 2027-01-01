import TensorCubicTime

/-! # All Lorentzian solutions for an arbitrary constant three-mode vertex -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable (T : Triple) {c : ℝ} {z : ℂ}

def G (T : Triple) (c t : ℝ) := -(ratio T (path c t)) / (hubble c:ℂ)^2

def Driven (c : ℝ) (v : ℂ) (A : ℝ → ℂ) :=
  ∀ t, HasDerivAt A (Complex.I * size c t * v - drift T c t * A t) t

theorem G_product (c t : ℝ) :
    G T c t * product T c t = weight T c t := by
  rw [G,weight,product,path,← divided T (denominator_point T c (size c t))]
  ring

theorem G_rate (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (G T c) (Complex.I * size c t - drift T c t * G T c t) t := by
  have h := (weight_rate T hc t).div (product_rate T hc t) (product_ne T c t)
  have e : G T c = fun t => weight T c t / product T c t :=
    funext fun s => (eq_div_iff (product_ne T c s)).mpr (G_product T c s)
  convert h using 1
  · have := product_ne T c t
    rw [← G_product]
    field_simp

theorem selected (hc : c ≠ 0) (v : ℂ) :
    Driven T c v (fun t => v * G T c t) := by
  intro t
  convert (G_rate T hc t).const_mul v using 1
  ring

variable {T} {v : ℂ} {A : ℝ → ℂ}

theorem Driven.constant (h : Driven T c v A) (hc : c ≠ 0) (s t : ℝ) :
    A s * product T c s - v * weight T c s =
    A t * product T c t - v * weight T c t := by
  let f (r : ℝ) := A r * product T c r - v * weight T c r
  have d (r : ℝ) : HasDerivAt f 0 r := by
    convert ((h r).mul (product_rate T hc r)).sub ((weight_rate T hc r).const_mul v)
      using 1
    ring
  exact is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) s t

theorem driven_iff (hc : c ≠ 0) : Driven T c v A ↔
    ∃ d : ℂ, ∀ t, A t = v * G T c t + d / product T c t := by
  constructor
  · intro h
    refine ⟨A 0 * product T c 0 - v * weight T c 0,fun t => ?_⟩
    rw [h.constant hc 0 t,← G_product]
    have := product_ne T c t
    field_simp
    ring
  · rintro ⟨d,h⟩ t
    have k := ((hasDerivAt_const t d).div (product_rate T hc t) (product_ne T c t))
    convert (selected T hc v t).add k using 1
    · exact funext h
    · rw [h t]
      have := product_ne T c t
      field_simp
      ring

#print axioms G_product
#print axioms G_rate
#print axioms selected
#print axioms Driven.constant
#print axioms driven_iff

end ADM.Quantum.HJ.TensorCubic
