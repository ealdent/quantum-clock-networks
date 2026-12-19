import Formal.ClockSelectorVacantStates

/-!
The minimum over all normalized states is exactly
m(2 + min(a, δ)). The target is a ground state at equality,
but that point has at least m+1 orthogonal minimizing rays.
Strictly greater coupling selects just the target.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) {a : ℝ}
variable (s : SymmetricOp G) (b : Lower G 1) (d : 0 ≤ δ)

theorem leak_at_most (C : Family Bool X) (u : ArraySpace m X → ℂ) :
    ∑ i, (leakage C i).cost u ≤ m * weight u := by
  calc
    _ ≤ ∑ _ : Fin m, weight u := by
      apply sum_le_sum
      intro i _
      linarith only [loss_one C i u,weight_nn (onSite (accept C) i u)]
    _ = _ := by simp

def values (P : Pair G δ) (a : ℝ) (m : ℕ) : Set ℝ :=
  {v | ∃ u : Sides m X → ℂ, weight u = 1 ∧ energy P a u = v}

include s b
theorem below (h : 0 ≤ a) (p : a ≤ δ) (u : Sides m X → ℂ) :
    ((m:ℝ)*(2+a))*weight u ≤ energy P a u := by
  have k := leak_cost (cell P) (wire m X u)
  rw [← charge_eq] at k
  have l := leak_at_most (cell P) (wire m X u)
  rw [wire_mass] at l
  have w := full_bound P a s b u
  change (m:ℝ)*(2+δ)*weight u - _ + _ ≤ _ at w
  linarith only [w,mul_le_mul_of_nonneg_left k h,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr p)]

include d
theorem minimum (h : 0 ≤ a) (e : 0 < m) :
    IsLeast (values P a m) ((m:ℝ)*(2 + min a δ)) := by
  rcases le_total a δ with p|p
  · rw [min_eq_left p]
    constructor
    · refine ⟨vacant P (0 : Cut m),vacancy_unit ..,?_⟩
      rw [vacancy_energy P a _ e]
      change ↑m*(2+δ) + (a-δ)*((m:ℝ)-((0:ℕ):ℝ)) = _
      push_cast; ring
    rintro _ ⟨u,z,rfl⟩
    simpa only [z,mul_one] using below P s b h p u
  rw [min_eq_right p]
  refine ⟨⟨prepared P (m+1),shared_unit _ _,shared_value P a m⟩,?_⟩
  rintro _ ⟨u,z,rfl⟩
  have w := lower P a s b d u
  rw [z,mul_one] at w
  exact (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr p) (charge_nonneg P u))).trans w

theorem selects_iff (e : 0 < m) :
    (∀ u : Sides m X → ℂ, energy P a u ≤ total (m+1) δ * weight u ↔
      ∃ c : ℂ, u = c • prepared P (m+1)) ↔ δ < a := by
  refine ⟨?_,fun p u => above P a s b d p u⟩
  intro p
  by_contra! k
  have w := (p (vacant P (0 : Cut m))).mp (by
    rw [vacancy_energy P _ _ e,vacancy_unit,mul_one]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr k) (by simp)))
  obtain ⟨c,z⟩ := w
  have f := vacancy_orth P (0 : Cut m) e
  rw [z,dot_scale_r,dot_self,prepared,shared_unit,Complex.ofReal_one,mul_one] at f
  have g := vacancy_unit P (0 : Cut m)
  rw [z,f,zero_smul,(weight_zero _).mpr rfl] at g
  exact zero_ne_one g

end ClockNetwork.Selection
