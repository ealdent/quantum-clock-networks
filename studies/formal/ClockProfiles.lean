import Formal.ClockMismatch

/-!
Test a common spatial amplitude in every program branch. This
deformation costs no field energy, even for coherent or pinned fields.
All active records still pass their local tests.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Program
open Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

open Readout
open scoped ComplexConjugate

variable [Fintype V] (F : Board G B) (h : Field V) (w : V → ℂ)

def profile : Wave G B := fun p => lift (run F p) (fun t => init h p * w t)

variable [Fintype B]

theorem profile_cost : fieldCost h (profile F h w) = 0 := by
  refine (field_zero h _).mpr (fun p i b a => ?_)
  unfold mismatch
  split
  next d =>
    have e : Valid (run F p) a.1 a.2 ↔ Valid (run F (Function.update p i b)) a.1 a.2 :=
      ⟨dormant d (fun _ n => (Function.update_of_ne n ..).symm),
       dormant d (fun _ n => Function.update_of_ne n ..)⟩
    simp only [profile,lift,e]
    split
    · linear_combination w a.1 * init_compatible h p i b
    simp
  rfl

omit [Fintype B] in
theorem profile_scale (p : V → Bool) (a : State G B) :
    profile F h w p a = init h p * lift (run F p) w a := by
  unfold profile lift; split <;> ring

theorem profile_norm {r : ℝ} (k : ∀ p, weight (lift (run F p) w) = r) :
    norm (profile F h w) = r := by
  have d (p) : weight (profile F h w p) = Complex.normSq (init h p) * r := by
    rw [show profile F h w p = _ from funext (profile_scale F h w p),weight_scale,k]
  simp only [norm,d,← sum_mul]
  change weight (init h) * r = _
  rw [init_unit,one_mul]

theorem profile_orth (k : ∀ p, centered (run F p) (lift (run F p) w)) :
    orth h (profile F h w) F := by
  intro c
  apply sum_eq_zero; intro p _
  rw [dot,family,overlap]
  simp only [profile_scale,← mul_sum,show ∑ a : Good (run F p), lift (run F p) w a.val = 0 from k p,
    mul_zero]

theorem profile_energy (track : Track G) :
    energy F h (profile F h w) = (∑ i, ∑ j, Laplacian.edge G.Adj w i j)/2 := by
  have term (p : V → Bool) (i j : V) :
      Laplacian.edge G.Adj (fun t => init h p * w t) i j =
        Complex.normSq (init h p) * Laplacian.edge G.Adj w i j := by
    unfold Laplacian.edge; split
    · rw [← mul_sub,Complex.normSq_mul]
    rw [mul_zero]
  rw [energy,profile_cost,add_zero]
  simp only [profile,lift_energy _ track,term,← mul_sum]
  have a (z x : ℝ) : (z*x)/2=z*(x/2) := mul_div_assoc ..
  simp only [a,← sum_mul]
  change weight (init h) * _ = _
  rw [init_unit,one_mul]

end ClockNetwork.Program
