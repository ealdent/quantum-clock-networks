import Formal.ClockToleranceAverages

/-!
Use the coherent sum of the 2(d−1) one-error cells
as the trial vector for the commutation residual.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (p : Choice d)
def adjacent (p q : Choice d) :=
  (q.1 ≠ p.1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2 ≠ p.2)
def stripe (q : Choice d) : ℂ := if adjacent p q then 1 else 0

theorem in_rest {x i : ZMod d} : i ∈ rest x ↔ i ≠ x := by simp [rest]

theorem row_value {K : Type} [AddCommMonoid K] (f : Choice d → K) (v : K) :
    (∀ i ∈ rest p.1, f (i,p.2)=v) → (∀ j ∈ rest p.2, f (p.1,j)=v) →
    sides p f = (rest p.1).card • v + (rest p.2).card • v := by
  intro a b
  rw [sides,sideA,sideB,sum_congr rfl a,sum_congr rfl b,sum_const,sum_const]

theorem stripe_weight : weight (stripe p) = 2*n d := by
  rw [weight,grid p,row_value p _ (1:ℝ)
    (fun i hi => by simp [stripe,adjacent,in_rest.mp hi])
    (fun j hj => by simp [stripe,adjacent,in_rest.mp hj])]
  have f : remote p (fun q => Complex.normSq (stripe p q)) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
      simp [stripe,adjacent,in_rest.mp hi,in_rest.mp hj]
  rw [f,nsmul_eq_mul,nsmul_eq_mul,size_rest,size_rest]
  simp [stripe,adjacent,two_mul]

theorem stripe_sum (f : Choice d → ℂ) :
    (∑ q, stripe p q * f q) = sides p f := by
  rw [grid p]
  have h : remote p (fun q => stripe p q * f q) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
      simp [stripe,adjacent,in_rest.mp hi,in_rest.mp hj]
  rw [h,show stripe p p = 0 by simp [stripe,adjacent],zero_mul,zero_add,add_zero]
  exact congrArg₂ (·+·)
    (sum_congr rfl fun i hi => by simp [stripe,adjacent,in_rest.mp hi])
    (sum_congr rfl fun j hj => by simp [stripe,adjacent,in_rest.mp hj])

end ClockNetwork.Tolerance
