import SplitSpatialAction

/-! # Exactly the translations act on finite polynomial states -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- The factorial Gram form is the inner product used to test the column. -/
theorem cauchy_schwarz {σ : Type} (f g : MvPolynomial σ ℂ) :
    Complex.normSq (gram f g) ≤ (gram g g).re * (gram f f).re := by
  letI : PreInnerProductSpace.Core ℂ (MvPolynomial σ ℂ) := (core σ).toCore
  have he : ‖gram f g‖ * ‖gram g f‖ ≤ (gram f f).re * (gram g g).re :=
    InnerProductSpace.Core.inner_mul_inner_self_le (𝕜:=ℂ) f g
  rw [←gram_symm g f,RCLike.norm_conj] at he
  rw [Complex.normSq_eq_norm_sq,pow_two,mul_comm (gram g g).re]
  exact he

variable {Y : Vec R} {B : NormalForm} {v : States}

theorem polynomial_bounded {w : States} (h : ∀ u, B u v = gram u w) : BoundedColumn B v :=
  ⟨(gram w w).re,fun u => by rw [h]; exact cauchy_schwarz u w⟩

theorem bounded_iff (hB : Encodes Cube.scale (shiftData Y) B) :
    BoundedColumn B v ↔ v = 0 ∨ Translation Y := by
  constructor
  · intro hb
    exact or_iff_not_imp_left.mpr fun hv => translation_of_bounded hB hv hb
  rintro (rfl|h)
  · exact ⟨0, fun u => by simp⟩
  exact polynomial_bounded fun u => h.acts hB u v

theorem shift_iff (Y : Vec R) (v : States) :
    BoundedColumn (ADM.Split.W.form (shift Y)) v ↔ v = 0 ∨ Translation Y :=
  bounded_iff (encodes_shift Y)

theorem vacuum_iff (Y : Vec R) :
    BoundedColumn (ADM.Split.W.form (shift Y)) 1 ↔ Translation Y := by
  rw [shift_iff,or_iff_right one_ne_zero]

private theorem separates {v w : States} (h : ∀ u, gram u v = gram u w) : v = w := by
  by_contra he
  have hp := gram_pos (sub_ne_zero.mpr he)
  have hz : gram (v-w) (v-w) = 0 := by
    rw [sub_eq_add_neg v w,gram_add_right,show -w = (-1:ℂ) • w by simp,gram_smul_right,h]
    ring
  rw [hz] at hp
  exact (lt_irrefl 0) hp

/-- A genuine linear endomorphism of the algebraic polynomial core. -/
def generator (h : Translation Y) : Op Cube.Frequency Slot where
  toFun := action Y
  map_add' v w := by
    apply separates
    intro u
    rw [gram_add_right,←h.acts (encodes_shift Y),←h.acts (encodes_shift Y),
      ←h.acts (encodes_shift Y),map_add]
  map_smul' c v := by
    apply separates
    intro u
    rw [RingHom.id_apply,gram_smul_right,←h.acts (encodes_shift Y),←h.acts (encodes_shift Y),
      map_smul,smul_eq_mul]

theorem generator_matrix (h : Translation Y) (u v : States) :
    ADM.Split.W.form (shift Y) u v = gram u (generator h v) :=
  h.acts (encodes_shift Y) u v

theorem generator_symmetric (h : Translation Y) (u v : States) :
    gram (generator h u) v = gram u (generator h v) := by
  rw [←gram_symm,←generator_matrix,←generator_matrix,ADM.Split.W.hermitian]

theorem generator_vacuum (h : Translation Y) : generator h 1 = 0 := by
  change restricted Y (window 1) 1 = 0
  simp [restricted,LinearMap.sum_apply,coupling,transfer_apply]

#print axioms cauchy_schwarz
#print axioms polynomial_bounded
#print axioms bounded_iff
#print axioms shift_iff
#print axioms vacuum_iff
#print axioms generator
#print axioms generator_matrix
#print axioms generator_symmetric
#print axioms generator_vacuum
end ADM.SplitWick.Domain.Spatial
