import Formal.ClockSelectorDiscount

/-!
Keep all free ring terms and add a static interaction of
strength a. Above the excitation spacing the free energy
saving cannot cover the price of leaving the selected ray.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)

def combined (m : ℕ) : Operator (Sides m X) := freeEnergy G m + (a:ℂ) • parent P m
def energy (u : Sides m X → ℂ) := (dot u (combined P a m u)).re

theorem combined_sym (s : SymmetricOp G) (m : ℕ) : SymmetricOp (combined P a m) := by
  intro u v
  have h : SymmetricOp (freeEnergy G m) := pair_sym _ (copies_sym G s)
  have k (x y : Sides m X → ℂ) : dot x (combined P a m y) =
      dot x (freeEnergy G m y) + (a:ℂ)*dot x (parent P m y) := by
    rw [combined,LinearMap.add_apply,dot_add_r,LinearMap.smul_apply,dot_scale_r]
  rw [← dual v (combined _ _ _ u),k,k,map_add,map_mul,Complex.conj_ofReal,dual,dual,
    h u v,parent_sym P m u v]

theorem split (u : Sides m X → ℂ) :
    energy P a u = (dot u (freeEnergy G m u)).re + a * charge P u := by
  rw [energy,combined,LinearMap.add_apply,dot_add_r,LinearMap.smul_apply,
    dot_scale_r,Complex.add_re,Complex.re_ofReal_mul,charge]

theorem shared_eigen (m : ℕ) :
    Eigen (combined P a m) (total (m+1) δ) (prepared P (m+1)) := by
  have k := (unique_kernel P (m:=m) _).mpr ⟨1,(one_smul _ _).symm⟩
  rw [Eigen,combined,LinearMap.add_apply,LinearMap.smul_apply,k,smul_zero,add_zero]
  exact sharp _

theorem eigen_energy {Y : Type} [Fintype Y] (F : Operator Y) (E : ℝ)
    (u : Y → ℂ) (p : Eigen F E u) :
    (dot u (F u)).re = E * weight u := by
  rw [show F u = _ from p,dot_scale_r,dot_self,← Complex.ofReal_mul,Complex.ofReal_re]

theorem shared_value (m : ℕ) :
    energy P a (m:=m) (prepared P (m+1)) = total (m+1) δ := by
  rw [energy,eigen_energy _ _ _ (shared_eigen P a m),prepared,shared_unit,mul_one]

theorem wire_mass (u : Sides m X → ℂ) : weight (wire m X u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self,wire_dot]

variable (s : SymmetricOp G) (k : Lower G 1)
include s k

theorem full_bound (u : Sides m X → ℂ) :
    total (m+1) δ * weight u - δ * (∑ i, (leakage (cell P) i).cost (wire m X u)) +
      a * charge P u ≤ energy P a u := by
  have b : Lower (independentOp G) 2 := by simpa using lower_pair G 1 k
  have h := all_pairs _ _ _ (cell_energy P) (pair_sym _ s) b (wire m X u)
  rw [wire_mass,rewire,wire_dot] at h
  rw [split,Register.total]
  exact add_le_add h le_rfl

end ClockNetwork.Selection
