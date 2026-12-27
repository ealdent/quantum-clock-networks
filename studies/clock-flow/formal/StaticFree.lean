import ClockFlow.StaticEffect
import ClockFlow.CompareQubit

/-! If tests are freely assigned, even sharp binary questions on a single extra stationary qubit fit any table of individual rates. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module Matrix Conserving
open GroundRelation (density)
open Tag (weight)
open Answer (dot)
open scoped ComplexOrder MatrixOrder
variable {T I G : Type*} [Fintype I] [DecidableEq I] {X Y R U A B : Operator I}
  {H : G → Operator I} {W : Set (Operator I)} {F : T → Operator I} {p δ : T → ℝ}
variable {P : G → Operator I}
open scoped Matrix.Norms.L2Operator
open Recall (effect)
variable {c : T → ℝ}

open Recall (north north_proj Qubit spin)

def coin (a : ℝ) : Operator I := a • (1:Operator I)

theorem any_rate (r : density R) (a : ℝ) :
    dot R (coin a)=a := by
  rw [coin,Answer.dot_symm,Answer.dot_scale,Answer.dot_symm,Recall.dot_max,Recall.mass,r.2,
    Complex.one_re,mul_one]

theorem any_table (r : density R) (h : ∀ t, p t ∈ Set.Icc (0:ℝ) 1) :
    ∃ F : T → Operator I, (∀ t, effect (F t)) ∧ (∀ t A, Commute A (F t)) ∧
      ∀ t, dot R (F t)=p t := by
  refine ⟨fun t => coin (p t),fun t => ?_,fun t A => (Commute.one_right A).smul_right _,
    fun t => any_rate r (p t)⟩
  exact ⟨smul_nonneg (h t).1 zero_le_one,
    (smul_le_smul_of_nonneg_right (h t).2 (zero_le_one' (Operator I))).trans_eq (one_smul _ _)⟩

def probe (a : ℝ) := spin (2*a-1) (Real.sqrt (1-(2*a-1)^2))

theorem sharp {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : IsStarProjection (probe a) := by
  apply Recall.spin_proj
  have n : 0≤1-(2*a-1)^2 := by nlinarith [h.1,h.2]
  rw [Real.sq_sqrt n]
  ring

theorem chance (a : ℝ) : dot north (probe a)=a := by
  rw [north,probe,Recall.spin_dot]
  ring

theorem pure : density north := by
  refine ⟨nonneg_iff_posSemidef.mp north_proj.nonneg,?_⟩
  norm_num [north,spin,trace,Fin.sum_univ_two]

theorem fixed (h : ∀ t, p t ∈ Set.Icc (0:ℝ) 1) :
    ∃ F : T → Qubit, (∀ t, IsStarProjection (F t)) ∧
      ∀ t, dot north (F t)=p t :=
  ⟨fun t => probe (p t),fun t => sharp (h t),fun t => chance (p t)⟩

end ClockFlow.StaticTest
