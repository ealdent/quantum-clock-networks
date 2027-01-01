import SliceMultiLocal

/-! # Pointwise extensions in the evolving frame -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Transport
open Pair Sample Dressed
open Sample.Binary (weights site)
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : Bool → Frame) (i₀ : Bool) (Q L : Op E) (h : ℝ)
  (A : Path E) (T : Surface → ℝ)
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

/-- A section endomorphism that commutes on the entire test domain.
At each connected surface the output may depend arbitrarily on the
surface, but two equal section values must have equal outputs. -/
def Local (F : Bool → Frame) (i₀ : Bool) (Q L : Op E) (h : ℝ) (A : Path E)
    (T : Surface → ℝ) : Prop :=
  ∃ Ω : Module.End ℂ ↥(space A h T (chart F i₀) site),
    (∀ R, Connected (chart F i₀) site (horizontal 0) R →
      ∀ Φ Ψ : ↥(space A h T (chart F i₀) site),
        Φ.val R = Ψ.val R → (Ω Φ).val R = (Ω Ψ).val R) ∧
    (∀ Ψ : ↥(space A h T (chart F i₀) site),
      (Ω Ψ).val (horizontal 0) = L (Ψ.val (horizontal 0))) ∧
    ∀ {N : X → ℝ} {B : X → X} (hn : Regular site ℝ N) (hb : Regular site X B),
      Commute Ω (gen F i₀ (weights Q) h A T hn hb)

theorem undress (ht : T (horizontal 0) = 0)
    (he : Local F i₀ Q L h A T) : Extension F i₀ Q L h := by
  obtain ⟨Ω,hp,hl,hc⟩ := he
  let e := dress A h T (chart F i₀) site
  refine ⟨e.symm.conj Ω,?_,?_,?_⟩
  · intro R hr Φ Ψ heq
    simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm]
    have hy : (e Φ).val R = (e Ψ).val R := congrArg (A.U h⁻¹ 0 (T R)) heq
    exact congrArg (A.U h⁻¹ (T R) 0) (hp R hr (e Φ) (e Ψ) hy)
  · intro v
    simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm]
    unfold e
    rw [undress_apply,hl,dress_apply,ht,A.U_self]
    rfl
  intro N B hn hb
  let G := Multi.gen F i₀ (weights Q) h hn hb
  have hq : Commute Ω (e.conj G) := hc hn hb
  apply LinearMap.ext
  intro Φ
  apply e.injective
  have hg := LinearMap.congr_fun hq.eq (e Φ)
  simp only [Module.End.mul_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at hg
  simp only [Module.End.mul_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply]
  exact hg

theorem Local.of_commute (ht : T (horizontal 0) = 0)
    (hl : Commute L Q) : Local F i₀ Q L h A T := by
  refine ⟨lift F i₀ h A T site L,?_,?_,?_⟩
  · intro R _ Φ Ψ he
    exact congrArg (rotate h A (T R) L) he
  · intro Ψ
    rw [lift_apply,ht,rotate,A.U_self,one_mul,mul_one]
  intro N B hn hb
  apply commutes
  rintro (_|_)
  · exact hl
  exact (Commute.one_right _).sub_right hl
#print axioms undress
#print axioms Local.of_commute

end Multi.Transport

end ADM.Slice
