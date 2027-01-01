import SliceMultiTransport

/-! # Frame coefficients and observables in a moving fiber -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Transport
open Pair Sample Dressed
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ)
  (A : Path E) (T : Surface → ℝ)
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

/-- The operator on the evolved fiber corresponding to a fixed initial operator. -/
def rotate (h : ℝ) (A : Path E) (t : ℝ) (L : Op E) : Op E :=
  A.U h⁻¹ 0 t * L * A.U h⁻¹ t 0

theorem rotate_on (t : ℝ) (L : Op E) (v : E) :
    rotate h A t L (A.U h⁻¹ 0 t v) = A.U h⁻¹ 0 t (L v) := by
  change A.U h⁻¹ 0 t (L (A.U h⁻¹ t 0 (A.U h⁻¹ 0 t v))) = _
  rw [A.U_inverse]

theorem gen_event (x : X) {R : Surface} (hh : h ≠ 0)
    (Ψ : ↥(space A h (event x) (chart F i₀) S)) (hg : Good (chart F i₀) S R) :
    (gen F i₀ P h A (event x) hn hb Ψ).val R =
      ∑ i, rotate h A (R x).1 (P i) (
        (-Complex.I * (h:ℂ)) • vary Ψ.val R (deform (F i) N B R) +
          (deform (F i) N B R x).1 • A.H (R x).1 (Ψ.val R)) := by
  simp only [gen,LinearEquiv.conj_apply_apply,dress_apply,Multi.gen_apply,
    Submodule.coe_sum,Finset.sum_apply,post_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Dressed.gen_event hh (point F i₀ i hn hb) Ψ hg,Dressed.gen_apply,
    show event x R = (R x).1 from rfl,rotate_on]
  rfl

/-- Time of the observation is a parameter of L. The current fiber is at T R. -/
def lift (S : Finset X) (L : Op E) : Module.End ℂ ↥(space A h T (chart F i₀) S) :=
  (dress A h T (chart F i₀) S).conj (post (chart F i₀) S L)

theorem lift_apply (L : Op E) (Ψ : ↥(space A h T (chart F i₀) S)) (R : Surface) :
    (lift F i₀ h A T S L Ψ).val R = rotate h A (T R) L (Ψ.val R) := rfl

theorem commutes (L : Op E) (hl : ∀ i, Commute L (P i)) :
    Commute (lift F i₀ h A T S L) (gen F i₀ P h A T hn hb) := by
  have he := (Multi.gen_commute F i₀ h hn hb hl).eq
  apply LinearMap.ext
  intro Ψ
  simp only [lift,gen,Module.End.mul_apply,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg (dress A h T (chart F i₀) S) (LinearMap.congr_fun he _)

theorem preserves (L : Op E) (hl : ∀ i, Commute L (P i))
    {Ψ : ↥(space A h T (chart F i₀) S)} (hs : Solves F i₀ P h A T Ψ) :
    Solves F i₀ P h A T (lift F i₀ h A T S L Ψ) := by
  intro N B hn hb
  have he := LinearMap.congr_fun (commutes F i₀ P h A T hn hb L hl).symm.eq Ψ
  rw [Module.End.mul_apply,Module.End.mul_apply,hs hn hb,map_zero] at he
  exact he
#print axioms rotate_on
#print axioms gen_event
#print axioms lift_apply
#print axioms commutes
#print axioms preserves

end Multi.Transport

end ADM.Slice
