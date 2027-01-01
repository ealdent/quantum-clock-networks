import ReciprocalShift

/-! # The shift difference is bounded away from zero on every positive metric -/
noncomputable section
namespace ADM.Quantum.Reciprocal
open TorusSpace Wheeler HJ Half Weight
open Positivity (axisShift axis_dir)
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1100000

variable {A B : L} {r : ℝ}

def probe (A B : L) (f : R) := atom (smear A f) - atom (smear B f)
def difference (A B : L) := D (axisShift 0 (cs 0)) (probe A B (sn 0)) -
    D (axisShift 0 (sn 0)) (probe A B (cs 0))

theorem paired_shift (hA : DensityFactor A r) (hB : DensityFactor B (-r)) :
    difference A B = (-Complex.I * (r:ℂ)) • (atom A + atom B) := by
  have e : difference A B = (hit A (cs 0) (sn 0) - hit A (sn 0) (cs 0)) -
      (hit B (cs 0) (sn 0) - hit B (sn 0) (cs 0)) := by
    rw [difference,probe,probe,map_sub,map_sub]
    unfold hit
    abel
  rw [e,two_shifts hA,two_shifts hB,Complex.ofReal_neg]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,Pi.smul_apply,
    Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

private theorem avg_nn (f : R) (h : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_cases h₁ : ∃ x, 0 < eval x f
  · obtain ⟨x,hx⟩ := h₁
    exact (avg_pos_of_point f h x hx).le
  push_neg at h₁
  have e : f = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (h₁ x) (h x)
  rw [e,map_zero]

theorem lower_bound (hp : Half.DensityPositive A) (hab : A*B = 1) (z : Q) :
    2 ≤ region.calculus.value z A + region.calculus.value z B := by
  have h : 0 ≤ avg (region.read z A + region.read z B - ((2:ℝ) • (1:R))) := by
    apply avg_nn
    intro x
    have e := congrArg (fun a => eval x (region.read z a)) hab
    simp only [map_mul,map_one] at e
    rw [map_sub,map_add,map_smul,map_one,smul_eq_mul,mul_one]
    apply nonneg_of_mul_nonneg_left _ (hp z x)
    calc
      _ = (eval x (region.read z A) - 1)^2 := by linear_combination e
      _ ≥ 0 := sq_nonneg _
  rw [map_sub,map_add,map_smul,avg_one,smul_eq_mul,mul_one] at h
  exact sub_nonneg.mp h

def gap (A B : L) : Wave := atom A + atom B - (2:ℂ) • seed

theorem gap_pos (hp : Half.DensityPositive A) (hab : A*B = 1) (z : Q) :
    OrderTest.Nonneg ((gap A B).val z) := by
  refine ⟨_,sub_nonneg.mpr (lower_bound hp hab z),?_⟩
  simp only [gap,Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,atom_apply,seed_apply,mul_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_ofNat]

#print axioms paired_shift
#print axioms lower_bound
#print axioms gap_pos
end ADM.Quantum.Reciprocal
