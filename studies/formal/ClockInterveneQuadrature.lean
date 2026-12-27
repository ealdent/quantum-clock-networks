import Formal.ClockInterveneLocalTests

/-! Read the real or imaginary quadrature of an energy-degenerate
transition. The tensor calculations also handle a change confined to
one of the two laboratories. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

variable {L R : Type}
open scoped Classical

theorem probe_sum [Fintype L] (p q : L) (z : ℂ) (f : Table L) :
    weight f (probe p q z) = f q p*z + f p q*conj z := by
  simp only [weight,probe,mul_add,sum_add_distrib]
  simp [offsetAt,ite_and]

theorem spot_sum [Fintype L] (p : L) (f : Table L) :
    weight f (diagAt p) = f p p := by
  simp [weight,diagAt,ite_and]

variable [Fintype L] [Fintype R]

theorem expand (ρ : Table (L × R)) (A : Table L) (B : Table R) :
    weight ρ (tensor A B) =
    weight (fun i j => weight (fun k l => ρ (i,k) (j,l)) B) A := by
  simp only [weight,Fintype.sum_prod_type (α₁ := L) (α₂ := R),tensor,withProgram,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem main_pair {ρ : Table (L × R)} (s : State ρ)
    (p q : L) (r t : R) (z w : ℂ) :
    agree ρ (probe p q z) (probe r t w) =
      1/2 + (ρ (p,r) (q,t) * conj z * conj w).re + (ρ (p,t) (q,r) * conj z * w).re := by
  rw [chance s,expand,probe_sum]
  simp only [probe_sum]
  rw [entry_symm s.gram (q,r) (p,t),entry_symm s.gram (q,t) (p,r)]
  simp only [add_re,mul_re,mul_im,add_im,conj_re,conj_im]
  ring

theorem first_conditional {ρ : Table (L × R)} (s : State ρ) (p : L) (r t : R) (w : ℂ) :
    agree ρ (diagAt p) (probe r t w) = 1/2 + (ρ (p,r) (p,t) * conj w).re := by
  rw [chance s,expand,spot_sum]
  simp only [probe_sum]
  rw [entry_symm s.gram (p,t) (p,r)]
  simp only [add_re,mul_re,conj_re,conj_im]
  ring

theorem second_conditional {ρ : Table (L × R)} (s : State ρ) (p q : L) (r : R) (z : ℂ) :
    agree ρ (probe p q z) (diagAt r) = 1/2 + (ρ (p,r) (q,r) * conj z).re := by
  rw [chance s,expand,probe_sum]
  simp only [spot_sum]
  rw [entry_symm s.gram (q,r) (p,r)]
  simp only [add_re,mul_re,conj_re,conj_im]
  ring

end ClockNetwork.Intervene.Visibility
