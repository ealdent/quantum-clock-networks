import JetStatesClassification

/-! # The same theorem starting from a positive sesquilinear form alone -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock.Moments MeasureTheory UniformSpace
open Half.Classification (gaussian)
open scoped InnerProductSpace ComplexConjugate NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1180000

abbrev Gram (V : Type) [AddCommMonoid V] [Module ℂ V] :=
  V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ

namespace Gram
variable {V : Type} [AddCommMonoid V] [Module ℂ V] (G : Gram V)
  (hp : ∀ p, Nonnegative (G p p))

include hp in
theorem hermitian (x y : V) : conj (G y x) = G x y := by
  have a := (hp (x+y)).1
  have b := (hp (x+Complex.I • y)).1
  have hx := (hp x).1
  have hy := (hp y).1
  simp only [map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,RingHom.id_apply,
    smul_eq_mul,Complex.conj_I,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,hx,hy] at a b
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

include hp in
theorem by_completion {goal : Prop}
    (h : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : V →ₗ[ℂ] E),
      (∀ p q, ⟪J p,J q⟫_ℂ = G p q) → goal) : goal := by
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  letI a : PreInnerProductSpace.Core ℂ V := {
    inner := fun x y => G x y
    conj_inner_symm := hermitian G hp
    re_inner_nonneg := fun x => (hp x).2
    add_left := by intro x y z; rw [map_add]; rfl
    smul_left := by intro x y c; rw [map_smulₛₗ]; rfl }
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : NormedSpace ℂ V := InnerProductSpace.Core.toNormedSpace
  letI : InnerProductSpace ℂ V := { a with
    norm_sq_eq_re_inner := fun x => Real.sq_sqrt (hp x).2 }
  apply h (Completion V) (Completion.toComplₗᵢ.toLinearMap)
  intro x y
  change ⟪(↑x:Completion V),(↑y:Completion V)⟫_ℂ = G x y
  rw [Completion.inner_coe]
  rfl
end Gram

variable {u : Interaction} {Λ : ℝ}

structure Admissible (G : Gram (Cyclic u Λ)) : Prop where
  pos : ∀ p, Nonnegative (G p p)
  unit : G (cyclicUnit u Λ) (cyclicUnit u Λ) = 1
  normal : ∀ N p q, G (Hcyc u Λ N p) q = G p (Hcyc u Λ N q)
  spatial : ∀ X p q, G (Dcyc u Λ X p) q = G p (Dcyc u Λ X q)

theorem gram_classification (G : Gram (Cyclic u Λ)) :
    Admissible G ↔ ∃ μ : Measure ℝ≥0, HasMoments μ ∧ IsProbabilityMeasure μ ∧
      ∀ p q, G p q = ∫ t, gaussian t (symbol u Λ p) (symbol u Λ q) ∂μ := by
  constructor
  · intro h
    refine Gram.by_completion G h.pos ?_
    intro E _ _ J e
    have hk : Kinematic J := {
      unit := by rw [e,h.unit]
      normal := fun N p q => by rw [e,e,h.normal]
      spatial := fun X p q => by rw [e,e,h.spatial] }
    obtain ⟨μ,hm,hp,hr⟩ := hk.classify
    exact ⟨μ,hm,hp,fun p q => by rw [← e,hr]⟩
  · rintro ⟨μ,hm,hp,he⟩
    have r := realize_represents u Λ hm
    have k := r.kinematic hm hp
    have e (p q : Cyclic u Λ) :
        G p q = ⟪realize u Λ hm p,realize u Λ hm q⟫_ℂ := (he p q).trans (r p q).symm
    refine ⟨?_,by rw [e,k.unit],fun _ _ _ => by rw [e,e,k.normal],fun _ _ _ => by rw [e,e,k.spatial]⟩
    intro p
    rw [e,inner_self_eq_norm_sq_to_K]
    change Nonnegative ((‖realize u Λ hm p‖:ℂ)^2)
    rw [← Complex.ofReal_pow]
    exact ⟨rfl,sq_nonneg _⟩

#print axioms Gram.hermitian
#print axioms Gram.by_completion
#print axioms gram_classification
end ADM.Quantum.JetStates
