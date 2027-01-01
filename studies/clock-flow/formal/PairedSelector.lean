import ClockFlow.PartitionCriteria
import ClockFlow.CoherenceCubic

/-! A signed observable exchanges two registers only on a selected
set of basis labels. Off that set it contributes zero. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def gate (f : I → I) (d : I → Prop) [DecidablePred d] : Operator I :=
  Matrix.of fun i j => if d i then if f i=j then 1 else 0 else 0

variable {f : I → I} {d : I → Prop} [DecidablePred d]

omit [Fintype I] in
theorem gate_herm (h : Function.Involutive f) (b : ∀ i, d (f i) ↔ d i) :
    (gate f d).IsHermitian := by
  ext i j : 1
  by_cases a : f i=j
  · subst j
    simp [gate,h i,b]
  have k : f j≠i := fun z => a ((congrArg f z).symm.trans (h j))
  simp [gate,a,k]

theorem left (f : I → I) (d : I → Prop) [DecidablePred d] (A : Operator I) (i j : I) :
    (gate f d*A) i j=if d i then A (f i) j else 0 := by
  by_cases k : d i <;> simp [gate,Matrix.mul_apply,ite_mul,k]

theorem right (h : Function.Involutive f) (b : ∀ i, d (f i) ↔ d i)
    (A : Operator I) (i j : I) : (A*gate f d) i j=if d j then A i (f j) else 0 := by
  have q := left f d Aᴴ j i
  rw [← (gate_herm h b).eq,← conjTranspose_mul] at q
  simpa only [conjTranspose_apply,apply_ite (star : ℂ → ℂ),star_star,star_zero] using
    congrArg (star : ℂ → ℂ) q

theorem gate_cubic (h : Function.Involutive f) (b : ∀ i, d (f i) ↔ d i) :
    gate f d*gate f d*gate f d=gate f d := by
  ext i j : 1
  rw [Matrix.mul_assoc,left,left,h]
  by_cases v : d i <;> simp [v,b,gate]

theorem gate_trace (f : I → I) (d : I → Prop) [DecidablePred d] (A : Operator I) :
    dot (gate f d) A=∑ i, if d i then (A (f i) i).re else 0 := by
  simp [dot,trace,left,Complex.re_sum,apply_ite Complex.re]

end ClockFlow.Paired
