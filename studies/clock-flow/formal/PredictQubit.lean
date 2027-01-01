import ClockFlow.PredictBorn
import ClockFlow.LagRows
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! The sharp computational reading on a complex qubit, viewed
with its real inner product. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real Finset

abbrev Bit := EuclideanSpace ℂ (Fin 2)
abbrev Three := Multiplicative (Fin 3)

def cell (u v : ℂ) : Bit := WithLp.toLp 2 ![u,v]

@[simp] theorem cell_left (u v : ℂ) : cell u v 0=u := rfl
@[simp] theorem cell_right (u v : ℂ) : cell u v 1=v := rfl

theorem split_sq (v : Bit) : ‖v‖^2=‖v 0‖^2+‖v 1‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

theorem split_inner (v w : Bit) :
    inner ℝ v w=inner ℝ (v 0) (w 0)+inner ℝ (v 1) (w 1) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]

def axes : Readings Bool Bit where
  zone i v := ‖v‖=1 ∧ (if i then v 0 else v 1)=0
  unit h := h.1
  nonempty i := by
    have h (v : Bit) (a : ‖v 0‖^2 + ‖v 1‖^2 = 1) : ‖v‖=1 := by
      rw [← split_sq] at a
      nlinarith [norm_nonneg v]
    cases i
    · exact ⟨cell 1 0,h _ (by simp),rfl⟩
    exact ⟨cell 0 1,h _ (by simp),rfl⟩
  orth := by
    intro i j v w n p q
    cases i <;> cases j <;> simp_all [split_inner]

def filterBit (i : Bool) (v : Bit) : Bit :=
  if i then cell 0 (v 1) else cell (v 0) 0

def meter : Sharp axes where
  proj := filterBit
  orth := by
    intro i x y h
    cases i <;> simp_all [split_inner,filterBit,axes]
  normal := by
    intro i x h
    refine ⟨?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
    cases i <;> simp [filterBit]

theorem measured (i : Bool) (v : Bit) :
    born meter i v=if i then ‖v 1‖^2 else ‖v 0‖^2 := by
  cases i <;> simp [born,split_sq,meter,filterBit]

end ClockFlow.SharpPrediction
