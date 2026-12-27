import Formal.ClockSelectorInteraction

/-!
Strictly above the threshold the ground state of the sum
is unique, on the whole physical space. The energy comparison
retains the original contribution of every uncoupled ring.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)

theorem leak_cost (C : Family Bool X) (u : ArraySpace m X → ℂ) :
    ∑ i, (leakage C i).cost u ≤ loss C u := by
  have f : 0 ≤ defects C u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Test.nonneg ..
  have g : 0 ≤ strain (profile C u) := weight_nn _
  have k := ground_bound C u
  unfold restCost at k
  linarith

variable (s : SymmetricOp G) (b : Lower G 1) (d : 0 ≤ δ)
include s b d

theorem lower (u : Sides m X → ℂ) :
    total (m+1) δ * weight u + (a-δ) * charge P u ≤ energy P a u := by
  have k := leak_cost (cell P) (wire m X u)
  rw [← charge_eq] at k
  linarith only [full_bound P a s b u,mul_le_mul_of_nonneg_left k d]

theorem above (h : δ < a) (u : Sides m X → ℂ) :
    energy P a u ≤ total (m+1) δ * weight u ↔ ∃ c : ℂ, u = c • prepared P (m+1) := by
  constructor
  · intro w
    apply (unique P u).mp
    by_contra k
    have y := mul_pos (sub_pos.mpr h) (lt_of_le_of_ne (charge_nonneg P u) (Ne.symm k))
    linarith only [y,w,lower P a s b d u]
  rintro ⟨c,rfl⟩
  have eq : Eigen (combined P a m) (total (m+1) δ) (c • prepared P (m+1)) := by
    rw [Eigen,map_smul,show combined P a m _ = _ from shared_eigen P a m,smul_comm c]
  exact (eigen_energy _ _ _ eq).le

end ClockNetwork.Selection
