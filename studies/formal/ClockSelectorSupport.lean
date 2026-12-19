import Formal.ClockSelectorAlgebra

/-!
Disjoint coordinate operations commute on the whole product
space. At one coordinate the operator product lifts faithfully.
These statements will let us check conservation outside the code.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (F R : Operator Y) (i j : Fin m)

theorem matrix_sum (v : Y → ℂ) (x : Y) :
    F v x = ∑ y, v y * F (Meter.ket y) x := by
  have k : v = ∑ y, v y • Meter.ket y := by
    funext z; simp [Meter.ket]
  conv => lhs; rw [k,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

theorem apart (p : i ≠ j) :
    Commute (onSite F i) (onSite R j) := by
  apply LinearMap.ext
  intro u
  funext x
  change F (fun y => R (fun z => u (Function.update (Function.update x i y) j z))
    ((Function.update x i y) j)) (x i) =
    R (fun z => F (fun y => u (Function.update (Function.update x j z) i y))
    ((Function.update x j z) i)) (x j)
  rw [matrix_sum F,matrix_sum R]
  simp only [Function.update_of_ne p,Function.update_of_ne (Ne.symm p)]
  conv => lhs; arg 2; ext; lhs; rw [matrix_sum R]
  conv => rhs; arg 2; ext; lhs; rw [matrix_sum F]
  simp only [sum_mul,Function.update_comm p]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..

omit [Fintype Y] in
theorem lift_product : onSite (F * R) i = onSite F i * onSite R i := by
  apply LinearMap.ext
  intro u
  funext x
  change F (R (fun z => u (Function.update x i z))) (x i) =
    F (fun y => R (fun z => u (Function.update (Function.update x i y) i z))
      ((Function.update x i y) i)) (x i)
  simp only [Function.update_idem,Function.update_self]

theorem conserves (p : Commute R F) : Commute (onSite R i) (copies F (Fin m)) := by
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j
    show onSite R i * onSite F i = onSite F i * onSite R i
    rw [← lift_product,← lift_product,p.eq]
  exact apart _ _ i j h

theorem outer_conserves (s : SymmetricOp F) (u : Y → ℂ)
    (e : ℝ) (p : Eigen F e u) : Commute (outer u) F := by
  apply LinearMap.ext
  intro v
  change dot u (F v) • u = F (dot u v • u)
  rw [map_smul,dot_after s e u p,show F u = _ from p,mul_comm,mul_smul]

theorem distinguished (s : SymmetricOp F) (C : Family Bool Y)
    (e : ℝ) (p : ∀ b, Eigen F e (C.vec b)) :
    Commute (accept C) F ∧ (∀ b, Commute (bit C b) F) ∧ Commute (difference C) F := by
  have k (b : Bool) : Commute (bit C b) F := outer_conserves F s _ e (p b)
  refine ⟨(k _).add_left (k _),k,outer_conserves F s _ e ?_⟩
  rw [Eigen,map_sub,show F (C.vec false) = _ from p false,show F (C.vec true) = _ from p true,
    smul_sub]

end ClockNetwork.Selection
