import ClockFlow.FluxSubspace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Sqrt

/-! The three rotations are diagonal rephasings. They preserve
both the current and the readings of any diagonal state. -/
noncomputable section
namespace ClockFlow.Flux
open scoped ComplexConjugate
open Finset Matrix

abbrev Three := Fin 3
abbrev Box := Obs Three
def root : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def v : Three → ℂ := ![1,root,conj root]
def one : Three → ℂ := fun _ => 1
def bar (x : Three → ℂ) : Three → ℂ := fun i => conj (x i)
def next (x : Three → ℂ) : Three → ℂ := fun i => v i * x i

theorem root_square : root * root = conj root := by
  apply Complex.ext <;> simp [root,Complex.mul_re,Complex.mul_im]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem root_unit : root * conj root = 1 := by
  apply Complex.ext <;> simp [root,Complex.mul_re,Complex.mul_im]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem vun (i : Three) : v i * conj (v i) = 1 := by
  fin_cases i <;> simp [v,root_unit,mul_comm (conj root) root]

theorem vsq (i : Three) : v i * v i = conj (v i) := by
  fin_cases i <;> simp [v,root_square,← map_mul]

theorem vsum : ∑ i, v i = 0 := by
  rw [Fin.sum_univ_three]
  apply Complex.ext <;> simp [v,root]
  ring

theorem vbar : ∑ i, conj (v i) = 0 := by rw [← map_sum,vsum,map_zero]

def turn : Box →ₗ[ℝ] Box where
  toFun A := Matrix.of fun i j => v i * A i j * conj (v j)
  map_add' A B := by ext i j : 1; simp [mul_add,add_mul]
  map_smul' a A := by ext i j : 1; simp [Complex.real_smul]; ring

theorem turn_entry (P : Box) (i j : Three) :
    turn P i j = v i * P i j * conj (v j) := rfl

theorem turn_beam (d : ℝ) (x : Three → ℂ) :
    turn (beam d x) = beam d (next x) := by
  ext i j : 1
  simp only [turn_entry,beam_entry,next,map_mul]
  ring

theorem turn_weight (p : Three → ℝ) (P : Box) : weight p (turn P) = weight p P := by
  apply sum_congr rfl
  intro i _
  rw [turn_entry,show v i * P i i * conj (v i) = P i i by
    rw [mul_comm (v i),mul_assoc,vun,mul_one]]

theorem turn_flux (A : Edge Three) (P Q : Box) :
    flux A (turn P) (turn Q) = flux A P Q := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [angle,angle,turn_entry,turn_entry,
    show v i * P i j * conj (v j) * (v j * Q j i * conj (v i)) = P i j * Q j i by
      calc
        _ = v i * conj (v i) * (v j * conj (v j)) * (P i j * Q j i) := by ring
        _ = _ := by rw [vun,vun,one_mul,one_mul]]

theorem turn_ray {P : Box} (h : Ray P) : Ray (turn P) := by
  obtain ⟨d,x,b,u,rfl⟩ := h
  refine ⟨d,next x,b,?_,turn_beam d x⟩
  rw [← u,bracket,bracket]
  apply sum_congr rfl
  intro i _
  unfold next
  rw [map_mul]
  calc
    _ = v i * conj (v i) * (conj (x i) * x i) := by ring
    _ = _ := by rw [vun,one_mul]

theorem turn_pair {P Q : Box} (h : Pair P Q) : Pair (turn P) (turn Q) := by
  refine ⟨turn_ray h.1,turn_ray h.2.1,?_⟩
  suffices turn P * turn Q = turn (P*Q) by rw [this,h.2.2,map_zero]
  ext i j : 1
  rw [turn_entry,Matrix.mul_apply,Matrix.mul_apply,mul_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [turn_entry,turn_entry]
  calc
    _ = v k * conj (v k) * (v i * (P i k * Q k j) * conj (v j)) := by ring
    _ = _ := by rw [vun,one_mul]

def P := beam 3 one
def Q := beam 3 v
def R := beam 3 (bar v)

theorem turn_P : turn P = Q := by
  rw [P,Q,turn_beam,show next one = v by funext i; simp [next,one]]

theorem turn_Q : turn Q = R := by
  rw [Q,R,turn_beam,show next v = bar v from funext vsq]

theorem turn_R : turn R = P := by
  rw [R,P,turn_beam,show next (bar v) = one from funext vun]

end ClockFlow.Flux
