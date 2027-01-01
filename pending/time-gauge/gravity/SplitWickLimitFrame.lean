import SplitWickNormal
import Mathlib.Data.Complex.BigOperators

/-! # Sampled modes on one common polynomial domain

The set of active modes can grow while the alphabet of polynomial
variables stays fixed. A row identity alone is enough for locality.
-/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid
set_option maxHeartbeats 650000

/-- E contains unscaled real wave samples. The mode quadrature uses s,
and the resulting site quadrature uses t. -/
structure Frame (α β : Type) [DecidableEq α] where
  modes : Finset β
  E : α → β → ℝ
  s : ℝ
  t : ℝ
  orth : ∀ x y, s^2 * (∑ k ∈ modes, E x k * E y k) = if x = y then t^2 else 0

namespace Frame
variable {α β κ : Type} [DecidableEq α] (F : Frame α β)

def lift {V : Type} [AddCommMonoid V] [Module ℂ V] (u : Label β κ → V) (a : Label α κ) : V :=
  ∑ k ∈ F.modes, (F.E a.1 k:ℂ) • u (k,a.2)

theorem complex_orth (x y : α) :
    (F.s:ℂ)^2 * (∑ k ∈ F.modes, (F.E x k:ℂ) * F.E y k) =
      if x = y then (F.t:ℂ)^2 else 0 := by
  have h := congrArg Complex.ofReal (F.orth x y)
  push_cast at h
  by_cases he : x = y <;> simpa [he] using h

variable [DecidableEq κ]

private theorem site_factor {γ : Type} [DecidableEq γ] (s : ℝ) (a b : Label γ κ) :
    C s a b =
      if a.1 = b.1 then (s:ℂ)^2 * C 1 ((),a.2) ((),b.2) else 0 := by
  rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,j,_|_⟩ <;>
    by_cases h : x = y <;> by_cases g : i = j <;> simp [C,h,g] <;> ring

variable [DecidableEq β]

theorem contraction (a b : Label α κ) :
    (∑ k ∈ F.modes, ∑ j ∈ F.modes, ((F.E a.1 k:ℂ) * F.E b.1 j) *
      C F.s (k,a.2) (j,b.2)) = C F.t a b := by
  calc
    _ = ∑ k ∈ F.modes, ((F.E a.1 k:ℂ) * F.E b.1 k) *
          ((F.s:ℂ)^2 * C 1 ((),a.2) ((),b.2)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_eq_single_of_mem k hk,site_factor F.s]
      · simp
      intro j _ hj
      rw [C_other F.s (Ne.symm hj),mul_zero]
    _ = _ := by
      rw [←Finset.sum_mul,←mul_assoc,mul_comm _ ((F.s:ℂ)^2),F.complex_orth,site_factor F.t]
      split <;> simp

omit [DecidableEq κ] [DecidableEq β] in
private theorem lift_mul (u v : Label β κ → Op β κ) (a b : Label α κ) :
    F.lift u a * F.lift v b =
    ∑ k ∈ F.modes, ∑ j ∈ F.modes, ((F.E a.1 k:ℂ) * F.E b.1 j) •
       (u (k,a.2) * v (j,b.2)) := by
  rw [lift,lift,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

omit [DecidableEq κ] [DecidableEq β] in
/-- The lift of a commutator is the double sum of the mode commutators. -/
theorem lift_comm (u v : Label β κ → Op β κ) (a b : Label α κ) :
    F.lift u a * F.lift v b - F.lift v b * F.lift u a =
    ∑ k ∈ F.modes, ∑ j ∈ F.modes, ((F.E a.1 k:ℂ) * F.E b.1 j) •
       (u (k,a.2) * v (j,b.2) - v (j,b.2) * u (k,a.2)) := by
  rw [F.lift_mul,F.lift_mul]
  simp only [smul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem ccr (a b : Label α κ) :
    F.lift (field F.s) a * F.lift (field F.s) b - F.lift (field F.s) b * F.lift (field F.s) a =
      (C F.t a b - C F.t b a) • (1 : Op β κ) := by
  rw [F.lift_comm,←F.contraction a b,←F.contraction b a]
  have hs (c d : ℂ) : (c-d) • (1:Op β κ) = c • (1:Op β κ) - d • (1:Op β κ) := by module
  rw [hs]
  simp only [Grid.ccr,smul_smul,smul_sub,Finset.sum_sub_distrib,hs,Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (F.E a.1 _ : ℂ)]

def family (κ : Type) [DecidableEq κ] : Family (Label α κ) (Op β κ) where
  φ := F.lift (field F.s)
  C := C F.t
  ccr := F.ccr

@[simp] theorem family_C (a b : Label α κ) : (F.family κ).C a b = C F.t a b := rfl

def split (κ : Type) [DecidableEq κ] : Split (F.family κ) where
  up := F.lift (raise F.s)
  down := F.lift (lower F.s)
  field a := by
    change F.lift (field F.s) a = _
    simp only [lift]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [←smul_add]
    exact congrArg _ ((Grid.split β κ F.s).field (k,a.2))
  cross a b := by
    rw [←sub_eq_iff_eq_add',F.lift_comm,family_C,←F.contraction]
    simp only [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    have h := (Grid.split β κ F.s).cross (k,a.2) (j,b.2)
    change lower F.s _ * raise F.s _ = raise F.s _ * lower F.s _ + C F.s _ _ • _ at h
    rw [h,add_sub_cancel_left,smul_smul]
  commute a b := by
    rw [←sub_eq_zero,F.lift_comm]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    have h := (Grid.split β κ F.s).commute (k,a.2) (j,b.2)
    change lower F.s _ * lower F.s _ = lower F.s _ * lower F.s _ at h
    rw [h,sub_self,smul_zero]

#print axioms complex_orth
#print axioms contraction
#print axioms lift_comm
#print axioms ccr
#print axioms family
#print axioms family_C
#print axioms split
end Frame
end ADM.SplitWick.Wave
