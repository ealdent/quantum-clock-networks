import Formal.ClockWitnessPriceResult

/-!
The coefficient d in the overlap certificate cannot be
improved. For each error up to 1/d a pure state of the
three free banks saturates it on the full physical space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Real

def twoRows (ε : ℝ) (q : ZMod d) :=
  if q = 0 then √(1-d*ε) else if q = 1 then √(((d:ℝ)-1)*ε) else 0

variable (d2 : 2 ≤ d) {ε : ℝ} (e : 0 ≤ ε) (p : d*ε ≤ 1)
include d2 e p
theorem two_prob (w : ZMod d → ℝ) :
    (∑ q, w q * twoRows ε q ^ 2) = w 0*(1-d*ε) + w 1*(((d:ℝ)-1)*ε) := by
  have a : (0 : ZMod d) ≠ 1 := by
    haveI : Fact (1 < d) := ⟨d2⟩
    exact zero_ne_one
  have j : (2:ℝ) ≤ d := by exact_mod_cast d2
  have y (q : ZMod d) :
      w q * twoRows ε q ^ 2 = (if q=0 then w 0*(1-d*ε) else 0) +
        (if q=1 then w 1*(((d:ℝ)-1)*ε) else 0) := by
    by_cases h : q=0
    · subst q; simp [twoRows,a,Real.sq_sqrt (sub_nonneg.mpr p)]
    by_cases z : q=1
    · subst q; simp [twoRows,h,Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ (d:ℝ)-1) e)]
    simp [twoRows,h,z]
  simp only [y,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem two_resource : resource (d:=d) (twoRows ε) = 1 := by
  have j : (2:ℝ) ≤ d := by exact_mod_cast d2
  have h : capacity (1:ZMod d) = ((d:ℝ)-1)/d := by
    haveI : Fact (1 < d) := ⟨d2⟩
    rw [capacity,count,ZMod.val_one,max_eq_right (by omega : 1 ≤ d-1),Nat.cast_pred (by omega)]
  rw [resource,two_prob d2 e p (fun q => (capacity q)⁻¹),h,full_capacity,inv_one,one_mul]
  have u : (d:ℝ)-1 ≠ 0 := by linarith
  field_simp;ring

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)

theorem exact_overlap :
    ∃ u, weight u = 1 ∧ Eigen (freeThree G d) (Register.total d δ + level δ (center d)) u ∧
      success (left P d) (right P d) u = 1-ε ∧
      componentMass (left P d) (right P d) u 0 = 1-d*ε := by
  refine ⟨array (left P d) (right P d) (right P d) (twoRows ε),?_,
    array_energy _ (bank_ladder P d) (fun z => right_energy z P),?_,?_⟩
  · rw [array_weight,two_resource d2 e p]
  · rw [array_agreement]
    have g := two_prob d2 e p (fun _ => 1)
    simp only [one_mul] at g
    rw [g];ring
  rw [componentMass,array_component]
  have h : weight ((right P d).vec (translate 0)) = 1 := by
    apply Complex.ofReal_injective
    rw [← dot_self,Family.orth,if_pos rfl,Complex.ofReal_one]
  simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,Complex.normSq_ofReal,← mul_sum]
  rw [show ∑ y, Complex.normSq ((right P d).vec (translate 0) y) = 1 from h,
    mul_one,← sq,twoRows,if_pos rfl,Real.sq_sqrt (sub_nonneg.mpr p)]

end ClockNetwork.Witness
