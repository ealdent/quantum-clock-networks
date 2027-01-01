import SplitMixedRounding

/-! # A bounded positive lapse that reads the translation response -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

variable {u : R}

def cost (B : Stencil n) (a : Cell n → ℝ) (f : R) :=
  2 * mean n (sample n f * defect B a)

def signed (u : R) := (2:ℝ) • (u * sn 0)
def channel (B : Stencil n) := response B (sample n (sn 0)) (sample n (cs 0))

theorem binary_sq (h : Binary a) : a*a = (1/4:ℝ) • (1 : Cell n → ℝ) := by
  funext x
  rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,←sq,←sq_abs,h]
  norm_num

theorem signed_cost (hB : B 1 = 0) (h : Binary a) (hu : sample n u = a) :
    cost B a (signed u) = 2 * response B (sample n (sn 0)) a := by
  rw [cost,defect,binary_sq h,map_smul,hB,smul_zero,sub_zero]
  change _ = 2 * mean n (sample n (sn 0) * B a)
  have hs : sample n (signed u) = (2:ℝ) • (a * sample n (sn 0)) := by
    rw [←hu]
    exact (map_smul (gridCoeff n) (2:ℝ) (u * sn 0)).trans
      (congrArg ((2:ℝ) • ·) (map_mul (gridCoeff n) u (sn 0)))
  rw [hs]
  congr 2
  funext x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  have hx := congrFun (binary_sq h) x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply] at hx
  linear_combination 4 * sample n (sn 0) x * B a x * hx

theorem signed_bound (hu : ∀ x, |eval x u| ≤ 1/2) (x : Point) :
    |eval x (signed u)| ≤ 1 := by
  rw [signed,map_smul,map_mul,sn_eval,smul_eq_mul,abs_mul,abs_mul,abs_of_pos two_pos]
  linarith [mul_le_of_le_one_right (abs_nonneg (eval x u))
    (Real.abs_sin_le_one (x 0)),hu x]

theorem add_bias (B : Stencil n) (a : Cell n → ℝ) (f : R) :
    cost B a (2 + f) = cost B a 2 + cost B a f ∧
    cost B a (2 - f) = cost B a 2 - cost B a f := by
  have h : sample n (2 + f) = sample n 2 + sample n f := map_add (gridCoeff n) _ _
  have k : sample n (2 - f) = sample n 2 - sample n f := map_sub (gridCoeff n) _ _
  simp only [cost,h,k,add_mul,sub_mul,map_add,map_sub,mul_add,mul_sub,and_self]

theorem positive_test (h : ∀ x, |eval x u| ≤ 1) (B : Stencil n) (a : Cell n → ℝ) :
    ∃ f : R, (∀ x, 1 ≤ eval x f ∧ eval x f ≤ 3) ∧ cost B a u ≤ |cost B a f| := by
  obtain ⟨hp,hm⟩ := add_bias B a u
  by_cases h0 : 0 ≤ cost B a 2
  · refine ⟨2+u,fun x => ?_,?_⟩
    · rw [map_add,map_ofNat]
      constructor <;> linarith [(abs_le.mp (h x)).1,(abs_le.mp (h x)).2]
    · exact (by linarith : cost B a u ≤ cost B a (2+u)).trans (le_abs_self _)
  refine ⟨2-u,fun x => ?_,?_⟩
  · rw [map_sub,map_ofNat]
    constructor <;> linarith [(abs_le.mp (h x)).1,(abs_le.mp (h x)).2]
  exact (by linarith : cost B a u ≤ -cost B a (2-u)).trans (neg_le_abs _)

#print axioms binary_sq
#print axioms signed_cost
#print axioms signed_bound
#print axioms add_bias
#print axioms positive_test

end ADM.Split.MixTest
