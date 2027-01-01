import ClockFlow.PhaseStability

/-! How much of an arbitrary factor can lie along a distinguished ray?
Two Parseval identities on the four-index kernel. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open scoped ComplexConjugate
open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def orthon (U : J → I → ℂ) : Prop :=
  ∀ a b, ∑ i, U a i * conj (U b i) = if a=b then 1 else 0

def form (U V : J → I → ℂ) (f : J → J → ℂ) (i j : I) :=
  ∑ a, (∑ b, f a b * V b j) * U a i

theorem form_sq {U V : J → I → ℂ} (h : orthon U) (g : orthon V) (f : J → J → ℂ) :
    ∑ i, ∑ j, ‖form U V f i j‖^2 = ∑ a, ∑ b, ‖f a b‖^2 := by
  have u := squares U 1 (by simpa using h)
  have v := squares V 1 (by simpa using g)
  unfold form
  rw [sum_comm]
  simp_rw [u,one_mul]
  rw [sum_comm]
  simp_rw [v,one_mul]

theorem swap_sums {A B : Type*} [Fintype A] [Fintype B] (f : A → A → B → B → ℂ) :
    (∑ a, ∑ c, ∑ r, ∑ s, f a c r s) = ∑ r, ∑ s, ∑ a, ∑ c, f a c r s := by
  rw [← Fintype.sum_prod_type' (fun a c => ∑ r, ∑ s, f a c r s)]
  simp_rw [← Fintype.sum_prod_type' (fun r s => f _ _ r s)]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]

namespace Basis
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : Basis I A B)

def U (x : A × B) (i : I) := T.u x.1 x.2 i

theorem ortho : orthon T.U := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simpa [U] using T.dual a b c d

theorem conjugate : orthon (fun x i => conj (T.U x i)) := by
  intro x y
  simpa [map_sum,map_mul] using congrArg (conj : ℂ → ℂ) (T.ortho x y)

def bath (i : I) (r s : B) := ∑ a, conj (T.u a r i) * T.u a s i

theorem purity (i : I) :
    T.part (i,i) = ∑ r, ∑ s, ‖T.bath i r s‖^2 := by
  apply Complex.ofReal_injective
  rw [part,Fintype.sum_prod_type]
  simp only [bath,v,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  rw [swap_sums]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

def parallel (i : I) (x y : A × B) : ℂ :=
  if x.1 = y.1 then T.bath i x.2 y.2 else 0

def crossed (i : I) (x y : A × B) : ℂ := conj (T.u y.1 x.2 i) * conj (T.u x.1 y.2 i)

theorem parallel_sq (i : I) :
    ∑ x, ∑ y, ‖T.parallel i x y‖^2 = Fintype.card A * T.part (i,i) := by
  rw [T.purity]
  simp only [Fintype.sum_prod_type,parallel,apply_ite norm,ite_pow,norm_zero]
  conv_lhs =>
    arg 2; ext c
    arg 2; ext r
    rw [sum_comm]
  simp

theorem crossed_sq (i : I) :
    ∑ x, ∑ y, ‖T.crossed i x y‖^2 = 1 := by
  simp only [Fintype.sum_prod_type,crossed,norm_mul,RCLike.norm_conj,mul_pow]
  conv_lhs =>
    arg 2; ext c
    rw [sum_comm]
  simp only [← mul_sum,← sum_mul,T.unit,one_mul]

end Basis
end ClockFlow.PhaseOrbit
