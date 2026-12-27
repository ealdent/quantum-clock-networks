import Formal.ClockInterveneMenuDistance
import Formal.ClockInterveneAuditTrade

/-! Center any binary effect. Positivity of the effect and of its complement bound its squared size, independently of the process or number of observations that led to it. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype X]

def centered (E : Table X) : Table X := fun i j => 2*E i j - diagOne i j

theorem identity (x d : ℂ) :
    ‖2*x-d‖^2 + 4*(conj x*(d-x)).re = ‖d‖^2 := by
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im,
    re_ofNat,im_ofNat]
  ring

theorem budget {E : Table X} (e : Binary E) :
    (∑ x, ∑ y, ‖centered E y x‖^2) ≤ (Fintype.card X:ℝ) := by
  have b : (∑ x, ∑ y, ‖centered E y x‖^2) + 4 * (weight E (diagOne - E)).re =
      (Fintype.card X:ℝ) := by
    have t : (∑ x : X, ∑ y : X, ‖diagOne y x‖^2) = (Fintype.card X:ℝ) := by
      have q (x y : X) : ‖diagOne y x‖^2 = if y = x then (1:ℝ) else 0 := by
        by_cases h : y = x <;> simp [diagOne,h]
      simp [q]
    rw [← t]
    simp only [weight,re_sum,mul_sum,← sum_add_distrib,Pi.sub_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    convert identity (E y x) (diagOne y x) using 1
    rw [← entry_symm e.yes,centered]
  linarith [Decision.Internal.Filter.unnormalized e.yes e.no]

theorem cs (T E : Table X) :
    (weight T E).re ^ 2 ≤ (∑ x, ∑ y, ‖T x y‖^2) * ∑ x, ∑ y, ‖E y x‖^2 := by
  let u (p : X × X) := T p.1 p.2
  let v (p : X × X) := E p.2 p.1
  have g : |(weight T E).re| ≤ ∑ p, ‖u p‖ * ‖v p‖ := by
    refine (abs_re_le_norm _).trans ?_
    have e : weight T E = ∑ p, u p * v p := by rw [Fintype.sum_prod_type]; rfl
    rw [e]
    simpa only [norm_mul] using norm_sum_le univ (fun p => u p * v p)
  have t := sum_mul_sq_le_sq_mul_sq univ (fun p => ‖u p‖) (fun p => ‖v p‖)
  have r := (pow_le_pow_left₀ (abs_nonneg _) g 2).trans t
  simpa only [u,v,sq_abs,Fintype.sum_prod_type] using r

theorem centered_difference {R S : Table X} (r : State R) (s : State S) (E : Table X) :
    (weight (R-S) (centered E)).re = 2 * ((weight R E).re - (weight S E).re) := by
  have e (R : Table X) (r : State R) : weight R (centered E) = 2*weight R E - 1 := by
    have b : weight R diagOne = 1 := by simpa [weight,total,diagOne] using r.one
    rw [← b]
    simp only [weight,centered,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (2 : ℂ)]
  rw [difference_weight,e R r,e S s,sub_sub_sub_cancel_right,← mul_sub,
    mul_re,sub_re,re_ofNat,im_ofNat,zero_mul,sub_zero]

variable [Fintype A] [Fintype B]
variable {H : A → ℝ} {K : B → ℝ} {R S : Table (A × B)}

theorem stability (H : A → ℝ) (K : B → ℝ) (r : State R) (s : State S)
    {E : Table (A × B)} (e : Binary E) :
    ((weight (view H K R) E).re - (weight (view H K S) E).re)^2 ≤
      Fintype.card (A × B) * discrepancy H K R S := by
  have t := (cs (view H K R - view H K S) (centered E)).trans
    (mul_le_mul_of_nonneg_left (budget e)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have a : State (view H K R) := cut_state _ (cut_state _ r)
  have b : State (view H K S) := cut_state _ (cut_state _ s)
  rw [euclidean H K r s,centered_difference a b] at t
  linarith

end Menu

end ClockNetwork.Intervene.Visibility
