import SplitScalar

/-!
# The two displaced terms of the scalar Hessian

Differentiating along the entire fixed-metric scalar slice determines
the scalar component of the momentum and then of the Hessian. Any
calculus which realizes the separated observable on the same curves
has these components, independently of how it represents the atom.
-/

noncomputable section
namespace ADM.Quantum.Resonance
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

def response (e : Point) (f : R) : R := 2 * (translate e f + translate (-e) f)

theorem correlation_deriv (e : Point) (f h : R) :
    HasDerivAt (fun t : ℝ => correlation e (f + t • h))
      (avg (response e f * h)) 0 := by
  have u := JetVariation.line f h
  have j := (((JetVariation.const (2:R)).mul u).mul (u.translate e)).base.average
  simp only [zero_smul, add_zero, zero_mul, zero_add] at j
  have ht : translate (-e) 2 = 2 := rfl
  convert j using 1
  rw [map_add, avg_move e (2 * f), translate_mul, ht, ← map_add]
  unfold response
  congr 1
  ring

theorem response_deriv (e : Point) (f h b : R) :
    HasDerivAt (fun t : ℝ => avg (response e (f + t • h) * b))
      (avg (response e h * b)) 0 := by
  have u := JetVariation.line f h
  have j := (((JetVariation.const (2:R)).mul ((u.translate e).add (u.translate (-e)))).mul
    (JetVariation.const b)).base.average
  simpa only [response, zero_mul, mul_zero, add_zero, zero_add] using j

private theorem avg_separates (f g : R) (h : ∀ b, avg (f * b) = avg (g * b)) : f = g := by
  apply sub_eq_zero.mp
  apply avg_square
  rw [sub_mul, map_sub, h (f-g), sub_self]

variable {A : Type} (C : Calculus Q A (Fields J) (Fields J))
  (a : A) (e : Point) (z : Q)
  (hp : C.pair = pairing) (hv : C.vary = region.move)
  (hc : ∀ f, C.value (slice z f) a = correlation e f)

include hp hv hc

theorem momentum_slice (f : R) :
    C.momentum (slice z f) a none = response e f := by
  apply avg_separates
  intro h
  have d := C.dval (slice z f) (inc h) a
  simp_rw [hp, pairing_inc, hv, slice_move, hc] at d
  exact d.unique (correlation_deriv e f h)

theorem hessian_slice (f h : R) :
    C.hessian (slice z f) a (inc h) none = response e h := by
  apply avg_separates
  intro b
  have d := C.dmom (slice z f) (inc h) a (inc b)
  simp_rw [hp, pairing_inc, hv, slice_move, momentum_slice C a e z hp hv hc] at d
  exact d.unique (response_deriv e f h b)

omit hc in
theorem probe_hessian (he : ∀ y, C.value y a = probe e (g z).v y) (h : R) :
    C.hessian z a (inc h) none = response e h := by
  have hs (f : R) : C.value (slice z f) a = correlation e f :=
    (he _).trans (probe_slice e z f)
  simpa only [slice_self] using hessian_slice C a e z hp hv hs (phi z) h

#print axioms correlation_deriv
#print axioms response_deriv
#print axioms momentum_slice
#print axioms hessian_slice
#print axioms probe_hessian
end ADM.Quantum.Resonance
