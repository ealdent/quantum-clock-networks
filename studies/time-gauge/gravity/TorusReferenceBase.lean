import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Binary effects, a real antiunitary involution, and its two-channel lift -/
noncomputable section
namespace ADM.Quantum.Reference
open scoped InnerProductSpace ComplexConjugate
open Set
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {J : X ≃ₗᵢ[ℝ] X} {F : X →L[ℂ] X} {p : ℝ}
set_option maxHeartbeats 640000

structure Reversal (J : X ≃ₗᵢ[ℝ] X) : Prop where
  inv : Function.Involutive J
  anti : ∀ (z : ℂ) (x : X), J (z • x) = conj z • J x

def born (x : X) (F : X →L[ℂ] X) := (⟪x,F x⟫_ℂ).re

structure Effect [CompleteSpace X] (F : X →L[ℂ] X) : Prop where
  sa : IsSelfAdjoint F
  range : ∀ x, born x F ∈ Icc 0 (‖x‖^2)

theorem inner_re (J : X ≃ₗᵢ[ℝ] X) (x y : X) :
    (⟪J x,J y⟫_ℂ).re = (⟪x,y⟫_ℂ).re := by
  change RCLike.re ⟪J x,J y⟫_ℂ = RCLike.re ⟪x,y⟫_ℂ
  simp only [re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add,J.norm_map]

theorem Reversal.inner (h : Reversal J) (x y : X) :
    ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  apply Complex.ext
  · rw [Complex.conj_re,inner_re]
  · have hv := inner_re J x (Complex.I • y)
    rw [h.anti,inner_smul_right,inner_smul_right] at hv
    simpa only [Complex.conj_I,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,Complex.conj_im]
      using hv

/-- Real conjugation on both sides is a bounded complex-linear operator. -/
def mirror (h : Reversal J) (F : X →L[ℂ] X) : X →L[ℂ] X where
  toFun x := J (F (J x))
  map_add' x y := by simp only [map_add]
  map_smul' z x := by simp only [h.anti,map_smul,starRingEnd_self_apply,RingHom.id_apply]
  cont := J.continuous.comp (F.continuous.comp J.continuous)

theorem mirror_apply (h : Reversal J) (F : X →L[ℂ] X) (x : X) :
    mirror h F x = J (F (J x)) := rfl

theorem mirror_born (h : Reversal J) (F : X →L[ℂ] X) (x : X) :
    born x (mirror h F) = born (J x) F := by
  rw [born,born,mirror_apply,← inner_re J x _,h.inv]

theorem Effect.mirror [CompleteSpace X] (hf : Effect F) (h : Reversal J) : Effect (Reference.mirror h F) := by
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪Reference.mirror h F x,y⟫_ℂ = ⟪x,Reference.mirror h F y⟫_ℂ
    apply (starRingEnd ℂ).injective
    rw [← h.inner,← h.inner,mirror_apply,mirror_apply,h.inv,h.inv]
    exact hf.sa.isSymmetric _ _
  · intro x
    rw [mirror_born]
    simpa only [J.norm_map] using hf.range (J x)

abbrev Two (X : Type*) := WithLp 2 (X × X)
def join (x y : X) : Two X := WithLp.toLp 2 (x,y)

theorem join_inner (x y z w : X) :
    ⟪join x y, join z w⟫_ℂ = ⟪x,z⟫_ℂ + ⟪y,w⟫_ℂ := rfl

omit [InnerProductSpace ℂ X] in
theorem join_norm_sq (x y : X) : ‖join x y‖^2 = ‖x‖^2 + ‖y‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- Exchange the orientation channels and reverse each physical copy. -/
def J₂ (J : X ≃ₗᵢ[ℝ] X) (w : Two X) := join (J w.ofLp.2) (J w.ofLp.1)

def Invariant (J : X ≃ₗᵢ[ℝ] X) (G : Two X →L[ℂ] Two X) :=
  ∀ w, G (J₂ J w) = J₂ J (G w)

theorem J₂_join (J : X ≃ₗᵢ[ℝ] X) (x y : X) : J₂ J (join x y) = join (J y) (J x) := rfl

theorem J₂_inv (h : Reversal J) (w : Two X) : J₂ J (J₂ J w) = w := by
  change join (J (J w.ofLp.1)) (J (J w.ofLp.2)) = w
  rw [h.inv,h.inv]
  rfl

theorem Invariant.born_eq {G : Two X →L[ℂ] Two X} (hG : Invariant J G) (w : Two X) :
    born (J₂ J w) G = born w G := by
  rw [born,hG,J₂,J₂,join_inner,born,WithLp.prod_inner_apply,Complex.add_re,Complex.add_re,
    inner_re,inner_re,add_comm]

#print axioms Reversal.inner
#print axioms mirror_born
#print axioms Effect.mirror
#print axioms J₂_inv
#print axioms Invariant.born_eq
end ADM.Quantum.Reference
