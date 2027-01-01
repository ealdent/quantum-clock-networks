import SliceCommutator

/-! # Operator representation of a bracket of deformation fields -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

variable {D : Surface → Surface}

/-- Algebraic derivatives on the test domain have the opposite sign to
the bracket convention for deformations. -/
theorem derivative_bracket (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hu : Direction f S U) (hw : Direction f S W) (hd : Direction f S D)
    (he : ∀ A, Good f S A → ∀ x ∈ S,
      changeAlong U W A - changeAlong W U A =ᶠ[𝓝 x] D A) :
    derivative E hu * derivative E hw - derivative E hw * derivative E hu =
      -derivative E hd := by
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext A
  change delta f S U (delta f S W F.val) A - delta f S W (delta f S U F.val) A =
    -delta f S D F.val A
  by_cases hg : Good f S A
  · have h : Test f S F.val := F.property
    rw [h.commutator hu hw hg,delta_at hg,h.germs hg
      ((hu.change hw hg).sub (hw.change hu hg)) (hd.regular hg) (he A hg)]
  simp only [delta_off hg,sub_zero,neg_zero]

def generator (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (hu : Direction f S U) : Module.End ℂ ↥(domain f S E) :=
  (-Complex.I * (h:ℂ)) • derivative E hu

private theorem scalar_bracket {L : Type*} [AddCommGroup L] [Module ℂ L]
    (d e z : L) (q : ℂ) (a : d - e = -z) :
    (-q) • (-q) • d - (-q) • (-q) • e = q • (-q) • z := by
  rw [← smul_sub,← smul_sub,a]
  simp

theorem generator_bracket (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (hu : Direction f S U) (hw : Direction f S W) (hd : Direction f S D)
    (he : ∀ A, Good f S A → ∀ x ∈ S,
      changeAlong U W A - changeAlong W U A =ᶠ[𝓝 x] D A) :
    generator E h hu * generator E h hw - generator E h hw * generator E h hu =
      (Complex.I * (h:ℂ)) • generator E h hd := by
  unfold generator
  simp only [smul_mul_assoc,mul_smul_comm]
  rw [neg_mul]
  exact scalar_bracket (L := Module.End ℂ ↥(domain f S E)) _ _ _ (Complex.I * (h:ℂ)) (derivative_bracket E hu hw hd he)
#print axioms derivative_bracket
#print axioms generator_bracket

end ADM.Slice
