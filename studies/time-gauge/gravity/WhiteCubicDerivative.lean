import WhiteCubic
import Variation

/-! # The desired coefficient is the third derivative of the local cubic

The same calculation works for an arbitrary linear field projection. It
therefore applies directly to the finite polynomials before any limit. -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000


def directional (f : R) (F : R → ℂ) (x : R) : ℂ :=
  _root_.deriv (fun t : ℝ => F (x+t • f)) 0

def third (F : R → ℂ) (f g h : R) : R → ℂ :=
  directional h (directional g (directional f F))

theorem directional_core (p : P) (f : R) :
    directional f p.val = (d f p).val := by
  funext x
  simpa only [directional,zero_smul,add_zero] using (HalfFock.deriv f x p 0).deriv

theorem coefficient_of_third {p : P} {f g h : R} {z : ℂ}
    (he : ∀ x, third p.val f g h x = z) : coefficient (embed p) f g h = z := by
  have h3 : d h (d g (d f p)) = lit z := by
    apply Subtype.ext
    funext x
    simpa only [third,directional_core,lit_val] using he x
  rw [coefficient_core,h3,expect_lit]

private theorem power (u v : R) (n : ℕ) :
    Variation (fun t : ℝ => (u+t • v)^(n+1)) ((n+1) • (v*u^n)) := by
  induction n with
  | zero => simpa using (Variation.line u v)
  | succ n ih =>
    have e := ih.mul (Variation.line u v)
    simp only [zero_smul,add_zero,←pow_succ] at e
    convert e using 1
    simp only [nsmul_eq_mul,Nat.cast_succ,pow_succ]
    ring

def moment (A : R →ₗ[ℝ] R) (a : R) (c : ℂ) (n : ℕ) (x : R) : ℂ :=
  c * (avg (a*(A x)^n) : ℂ)

theorem directional_moment (A : R →ₗ[ℝ] R) (a f : R) (c : ℂ) (n : ℕ) :
    directional f (moment A a c (n+1)) = moment A (a*A f) (c*(n+1:ℂ)) n := by
  funext u
  have v : Variation (fun t : ℝ => a*(A (u+t • f))^(n+1))
      ((n+1) • (a*A f*(A u)^n)) := by
    simp only [map_add,map_smul]
    simpa only [zero_mul,zero_add,mul_smul_comm,mul_assoc] using
      (Variation.const a).mul (power (A u) (A f) n)
  rw [directional,moment,show (fun t : ℝ => moment A a c (n+1) (u+t • f)) =
    (fun t : ℝ => c*(avg (a*(A (u+t • f))^(n+1)):ℂ)) from rfl,
    (v.average.ofReal_comp.const_mul c).deriv,map_nsmul,nsmul_eq_mul]
  push_cast
  ring

theorem third_moment (A : R →ₗ[ℝ] R) (a f g h : R) (c : ℂ) (x : R) :
    third (moment A a c 3) f g h x = localForm a (6*c) (A f) (A g) (A h) := by
  rw [third,directional_moment A a f c 2,directional_moment A _ g _ 1,
    directional_moment A _ h _ 0,moment,pow_zero,mul_one,localForm]
  push_cast
  ring

theorem third_cubic (a f g h : R) (c : ℂ) (x : R) :
    third (fun u => c*(avg (a*u^3) : ℂ)) f g h x = localForm a (6*c) f g h :=
  third_moment (LinearMap.id (R:=ℝ)) a f g h c x

theorem no_third {a : R} (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0) {F : R → ℂ}
    (hF : ∀ u, F u = c * (avg (a*u^3) : ℂ)) (x : R) :
    ¬∃ ψ : Space, ∀ f g h, coefficient ψ f g h = third F f g h x := by
  rintro ⟨ψ,he⟩
  rw [funext hF] at he
  exact no_vector ha (mul_ne_zero (by norm_num : (6:ℂ) ≠ 0) hc)
    ⟨ψ,fun f g h => (he f g h).trans (third_cubic a f g h c x)⟩

#print axioms coefficient_of_third
#print axioms third_moment
#print axioms third_cubic
#print axioms no_third
end ADM.Quantum.HalfFock.WhiteCubic
