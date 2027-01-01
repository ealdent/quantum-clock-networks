import ConformalExtract
import ADMLocalBrackets

/-! # Commutator of field-dependent local conformal derivatives

Symmetry of the functional Hessian first gives the bracket after
integration. Testing with arbitrary fixed smooth factors makes this
an identity of local densities.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000


theorem avg_Z (z : Q) (f a : L) :
    avg (region.read z (Z f a)) = pairing (region.mom z a) (region.atPoint z (field f)) := by
  rw [read_Z,Region.euler]

theorem avg_Z_Z (z : Q) (f h a : L) :
    avg (region.read z (Z f (Z h a))) =
      pairing (region.hess z a (region.atPoint z (field f))) (region.atPoint z (field h)) +
      pairing (region.mom z a) (region.fieldD z (field h) (region.atPoint z (field f))) := by
  rw [avg_Z]
  have e := region.first_var z (Z h a) (region.atPoint z (field f))
  simp only [avg_Z] at e
  exact e.unique (region.field_pair_deriv z (region.momenta a) (field h)
    (region.atPoint z (field f)))

theorem read_sub (z : Q) (a b : L) :
    region.read z (a-b) = region.read z a - region.read z b :=
  map_sub (region.read z) a b

theorem field_bracket (z : Q) (f h : L) :
    region.fieldD z (field h) (region.atPoint z (field f)) -
      region.fieldD z (field f) (region.atPoint z (field h)) =
      region.atPoint z (field (Z f h - Z h f)) := by
  funext j
  have e : Z f (field h j) - Z h (field f j) = field (Z f h - Z h f) j := by
    rcases j with _ | ⟨i,k⟩
    · change Z f 0 - Z h 0 = 0
      rw [map_zero,map_zero]
      ring
    · change Z f (2*h*metric.q i k) - Z h (2*f*metric.q i k) =
        2*(Z f h - Z h f)*metric.q i k
      simp only [Z_mul,Z_two,Z_q]
      ring
  have he := congrArg (region.read z) e
  rw [read_sub,read_Z,read_Z] at he
  exact he

theorem avg_bracket (z : Q) (f h a : L) :
    avg (region.read z (Z f (Z h a))) - avg (region.read z (Z h (Z f a))) =
      avg (region.read z (Z (Z f h - Z h f) a)) := by
  rw [avg_Z_Z,avg_Z_Z,region.symmetric z a,avg_Z,← field_bracket,map_sub]
  ring

theorem Z_fixed (f : L) (b : R) : Z f (region.constant b) = 0 := by
  apply region.extForm
  intro z
  rw [read_Z,Region.velocity_const,map_zero]

theorem bracket (f h a : L) :
    Z f (Z h a) - Z h (Z f a) = Z (Z f h - Z h f) a := by
  apply region.extForm
  intro z
  suffices ∀ b : R,
      avg (region.read z (Z f (Z h a) - Z h (Z f a)) * b) =
        avg (region.read z (Z (Z f h - Z h f) a) * b) by
    apply sub_eq_zero.mp
    apply avg_square
    rw [sub_mul,map_sub,this _,sub_self]
  intro b
  have e := avg_bracket z f h (a * region.constant b)
  simp only [Z_mul,Z_fixed,mul_zero,add_zero,map_mul,Region.read_const] at e
  rw [read_sub,sub_mul,map_sub,e]

#print axioms avg_Z
#print axioms avg_Z_Z
#print axioms field_bracket
#print axioms bracket
end ADM.Quantum.Conformal
