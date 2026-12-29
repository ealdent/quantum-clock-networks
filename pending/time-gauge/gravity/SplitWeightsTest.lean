import SplitObstruction

/-!
# The displaced scalar Hessian for an arbitrary lapse

The scalar block sees the coefficient m = N / √det(q). Fix the
metric when taking the two scalar derivatives. The coefficient
therefore stays inside just one of the two translations.
-/

noncomputable section
namespace ADM.Quantum.Resonance
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem kernel_weight (N : R) (z : Q) :
    (kernel N).A z (region.mom z square) = inc ((N * (g z).w) * phi z) := by
  rw [kernel_A, mom_square, inc, inc, unpack_pack, Symbol.A_eq]
  apply congrArg pack
  apply Prod.ext
  · have h : Symbol.K (g z) (0 : Tensor R) = 0 := by
      funext i j
      simp [Symbol.K, both, pair_zero]
    simp only [h, smul_zero]
  · change N * half R * (g z).w * (2 * phi z) = N * (g z).w * phi z
    calc
      _ = (2 * half R) * (N * (g z).w * phi z) := by ring
      _ = _ := by rw [two_half, one_mul]

def weighted (e : Point) (m f : R) := avg ((2 * f) * translate e (m * f))

def action (e : Point) (m f : R) :=
  2 * (translate e (m * f) + m * translate (-e) f)

theorem weighted_slice (e : Point) (N : R) (z : Q) (f : R) :
    (region.wide (kernel N) e).value (slice z f) pairLabel =
      weighted e (N * (g z).w) f := by
  rw [pairLabel_value, probe, kernel_weight, mom_square]
  simp only [splitPair, inc, Fintype.sum_option, pack, Pi.zero_apply, zero_mul,
    map_zero, Finset.sum_const_zero, add_zero]
  rfl

theorem weighted_deriv (e : Point) (m f h : R) :
    HasDerivAt (fun t : ℝ => weighted e m (f + t • h))
      (avg (action e m f * h)) 0 := by
  have u := JetVariation.line f h
  have t := ((JetVariation.const m).mul u).translate e
  have j := (((JetVariation.const (2:R)).mul u).mul t).base.average
  simp only [zero_smul, add_zero, zero_mul, zero_add] at j
  have ht : translate (-e) 2 = 2 := rfl
  convert j using 1
  rw [map_add, avg_move e (2 * f), translate_mul (-e) 2 f, ht, ← map_add]
  unfold action
  congr 1
  ring

theorem action_deriv (e : Point) (m f h b : R) :
    HasDerivAt (fun t : ℝ => avg (action e m (f + t • h) * b))
      (avg (action e m h * b)) 0 := by
  have u := JetVariation.line f h
  have t := (((JetVariation.const m).mul u).translate e).add
    ((JetVariation.const m).mul (u.translate (-e)))
  have j := (((JetVariation.const (2:R)).mul t).mul (JetVariation.const b)).base.average
  simpa only [action, zero_mul, mul_zero, add_zero, zero_add] using j

private theorem separate_avg (f g : R) (h : ∀ b, avg (f * b) = avg (g * b)) : f = g := by
  apply sub_eq_zero.mp
  apply avg_square
  rw [sub_mul, map_sub, h (f-g), sub_self]

theorem weighted_momentum (e : Point) (N : R) (z : Q) (f : R) :
    (region.wide (kernel N) e).momentum (slice z f) pairLabel none =
      action e (N * (g z).w) f := by
  apply separate_avg
  intro h
  let C := region.wide (kernel N) e
  have d := C.dval (slice z f) (inc h) pairLabel
  change HasDerivAt (fun t => C.value (region.move (slice z f) (inc h) t) pairLabel)
    (pairing (C.momentum (slice z f) pairLabel) (inc h)) 0 at d
  simp_rw [C, pairing_inc, slice_move, weighted_slice] at d
  exact d.unique (weighted_deriv e _ f h)

theorem weighted_hessian (e : Point) (N : R) (z : Q) (h : R) :
    (region.wide (kernel N) e).hessian z pairLabel (inc h) none =
      action e (N * (g z).w) h := by
  let C := region.wide (kernel N) e
  have hs (f : R) : C.hessian (slice z f) pairLabel (inc h) none =
      action e (N * (g z).w) h := by
    apply separate_avg
    intro b
    have d := C.dmom (slice z f) (inc h) pairLabel (inc b)
    change HasDerivAt (fun t =>
      pairing (C.momentum (region.move (slice z f) (inc h) t) pairLabel) (inc b))
      (pairing (C.hessian (slice z f) pairLabel (inc h)) (inc b)) 0 at d
    simp_rw [C, pairing_inc, slice_move, weighted_momentum] at d
    exact d.unique (action_deriv e _ f h b)
  have d := hs (phi z)
  rw [slice_self] at d
  exact d

#print axioms kernel_weight
#print axioms weighted_slice
#print axioms weighted_deriv
#print axioms action_deriv
#print axioms weighted_momentum
#print axioms weighted_hessian
end ADM.Quantum.Resonance
