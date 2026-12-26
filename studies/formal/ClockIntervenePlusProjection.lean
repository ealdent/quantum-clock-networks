import Formal.ClockIntervenePrivateFit

/-! Each neutral register is tested for the uniform pure state. A projective measurement at each site implements the joint pass event. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
def plus (I : Type) [Fintype I] : Table I :=
  fun _ _ => ((Fintype.card I : ℂ)⁻¹)

def test (I : Type) [Fintype I] (b : Bool) :=
  if b then plus I else diagOne - plus I

variable [Fintype I]

theorem hermitian (b : Bool) (x y : I) :
    conj (test I b x y) = test I b y x := by
  cases b <;> simp [test,plus,diagOne,eq_comm]

variable [Nonempty I]

theorem product (b c : Bool) (x y : I) :
    ∑ z, test I b x z * conj (test I c y z) =
    if b = c then test I b x y else 0 := by
  have a : (Fintype.card I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have e : ∑ _ : I, ((Fintype.card I:ℂ)⁻¹ * (Fintype.card I:ℂ)⁻¹) =
      (Fintype.card I:ℂ)⁻¹ := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ a,one_mul]
  simp only [hermitian]
  cases b <;> cases c <;>
    simp only [test,plus,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false,
      Pi.sub_apply,diagOne,sub_mul,mul_sub,sum_sub_distrib,e,ite_mul,mul_ite,
      zero_mul,one_mul,mul_zero,mul_one,sum_ite_eq,mem_univ,sum_ite_eq'] <;> ring

theorem valid (b : Bool) : Positive (test I b) :=
  ⟨I,inferInstance,test I b,fun x y => by rw [product,if_pos rfl]⟩

theorem binary : Binary (plus I) := ⟨valid true,valid false⟩

def probe (I : Type) [Fintype I] : Send I I Bool := fun x y b => test I b x y

theorem isometry : Isometry (probe I) := by
  intro x y
  rw [sum_comm,Fintype.sum_bool]
  simp only [probe,product,if_true]
  simp only [test,if_true,Bool.false_eq_true,if_false,Pi.sub_apply]
  ring

omit [Nonempty I] in
theorem neutral : Conserves (0 : I → ℝ) 0 0 (probe I) := by
  intro i j b _
  simp

theorem pair (m : ℕ) : tensor (test (Fin m) true) (test (Fin m) true) =
    plus (Question m) := by
  funext i j
  simp [test,plus,Question,tensor,withProgram]

theorem coherent (m : ℕ) : commands m false false = plus (Question m) := by
  rw [← pair]
  have u : coin m false = test (Fin m) true := by
    funext i j
    simp [coin,outer,norm_amp,test,plus]
  rw [commands,u]
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
