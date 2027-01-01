import OscillatorGrade
import HJWeakModes
import HJTensorNorm

/-! # Third Hermite coefficients in the scalar Gaussian representation

We use ordered creation operators on the polynomial core. Their inner
products are those of the actual Hilbert completion, with no choice of
a measure supported on smooth fields. -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

/-- Third Wick polynomial. No factorial is divided out. -/
def wick (f g h : R) : P := rise f (rise g (rise h 1))

def coefficient (ψ : Space) (f g h : R) : ℂ := ⟪embed (wick f g h),ψ⟫_ℂ

theorem wick_layer (f g h : R) : Layer 3 (wick f g h) :=
  .up f (.up g (.up h (.const 1)))

theorem wick_apply (f g h x : R) :
    (wick f g h).val x = B f x * B g x * B h x -
      (B g h * B f x + B f h * B g x + B f g * B h x) := by
  rw [wick,rise_apply,rise_apply,rise_apply,mul_one,d_one,sub_zero,d_field,map_sub,d_step,
    d_field,d_lit,sub_zero]
  change B f x * (B g x * B h x - B h g) -
    (B g f * B h x + B g x * B h f) = _
  rw [B_symm h g,B_symm g f,B_symm h f]
  ring

/-- A polynomial's coefficient is its Gaussian averaged third derivative.
Constants, linear and quadratic terms disappear. -/
theorem coefficient_core (p : P) (f g h : R) :
    coefficient (embed p) f g h = expect (d h (d g (d f p))) := by
  have e : adj 1 = 1 := by rw [←lit_one,adj_lit,map_one]
  rw [coefficient,wick,embed_inner,rise_form,rise_form,rise_form,form_apply,e,one_mul]

theorem coefficient_sub_layer (ψ : Space) {n : ℕ} {p : P} (hp : Layer n p) (hn : n ≠ 3)
    (f g h : R) : coefficient (ψ - embed p) f g h = coefficient ψ f g h := by
  rw [coefficient,inner_sub_right,embed_inner,(wick_layer f g h).orthogonal hp (Ne.symm hn),
    sub_zero]
  rfl

theorem coefficient_sub_linear (ψ : Space) (u f g h : R) :
    coefficient (ψ - embed (field u)) f g h = coefficient ψ f g h := by
  rw [coefficient,inner_sub_right]
  change coefficient ψ f g h - coefficient (embed (field u)) f g h = _
  rw [coefficient_core,d_field,d_lit,map_zero,map_zero,sub_zero]

theorem wick_pairing (f g h u v w : R) :
    coefficient (embed (wick u v w)) f g h =
      B u f * (B v g * B w h + B w g * B v h) +
      B v f * (B u g * B w h + B w g * B u h) +
      B w f * (B u g * B v h + B v g * B u h) := by
  rw [coefficient_core]
  simp only [wick,Oscillator.cross,d_one,map_zero,add_zero,map_smul,map_add,smul_eq_mul,expect_one]
  ring

/-- Probes at distinct frequencies have two independent sine legs.
At least one must pair with a sine of different frequency. -/
def probe (a : R) (k : ℕ) : Space := embed (wick a (HJ.mode k) (HJ.mode k))

theorem probe_pairing (a : R) (k l : ℕ) :
    ⟪probe a k,probe a l⟫_ℂ =
      ((2 * avg (a*a) * avg (HJ.mode k * HJ.mode l)^2 +
        4 * avg (a*HJ.mode k) * avg (a*HJ.mode l) * avg (HJ.mode k * HJ.mode l) : ℝ) : ℂ) := by
  change coefficient (embed (wick a (HJ.mode l) (HJ.mode l))) a (HJ.mode k) (HJ.mode k) = _
  rw [wick_pairing,B_symm (HJ.mode l) (HJ.mode k),B_symm (HJ.mode l) a]
  unfold B
  push_cast
  ring

theorem probe_orthogonal (a : R) {k l : ℕ} (h : k ≠ l) :
    ⟪probe a k,probe a l⟫_ℂ = 0 := by
  rw [probe_pairing,HJ.mode_cross_avg h]
  simp

theorem probe_norm (a : R) {k : ℕ} (hk : 0 < k) :
    ‖probe a k‖ ^ 2 = avg (a*a)/2 + 2 * avg (a*HJ.mode k)^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),probe_pairing,HJ.mode_square_avg hk,
    RCLike.re_to_complex,Complex.ofReal_re]
  ring

#print axioms wick_layer
#print axioms wick_apply
#print axioms coefficient_core
#print axioms coefficient_sub_layer
#print axioms coefficient_sub_linear
#print axioms wick_pairing
#print axioms probe_orthogonal
#print axioms probe_norm
end ADM.Quantum.HalfFock.WhiteCubic
