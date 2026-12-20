import Formal.ClockFrozenHidden

/-!
The diagonal of a finite density matrix is a probability
law. An off-diagonal entry is bounded by the geometric
mean of its endpoint populations. This identifies the
occupied energies without choosing a decomposition.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Frozen
open Readout Resonance Register Offset Apparatus Grouped

open Epoch BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}
open scoped ComplexOrder
variable {T : Operator Z} {D : Z → Prop} {v : Mat (Z × Z)}

def pop (ρ : Mat Z) (i : Z) := (ρ i i).re

theorem gram (h : State ρ) : ∃ v : Z → Z → ℂ, ∀ i j, ρ i j = dot (v j) (v i) := by
  obtain ⟨w,e⟩ := ProgramPacking.rays h.positive
  refine ⟨fun i k => w k i,fun i j => ?_⟩
  rw [e,Matrix.sum_apply,dot]
  refine sum_congr rfl fun k _ => ?_
  exact mul_comm ..

theorem diagonal (h : State ρ) (i : Z) : ρ i i = (pop ρ i:ℂ) ∧ 0 ≤ pop ρ i := by
  obtain ⟨v,e⟩ := gram h
  rw [pop,e i i,dot_self,Complex.ofReal_re]
  exact ⟨rfl,weight_nn _⟩

theorem total (h : State ρ) : ∑ i, pop ρ i = 1 := by
  have v := congrArg Complex.re h.normalized
  simpa only [pop,Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] using v

theorem cauchy (h : State ρ) (i j : Z) : ‖ρ i j‖^2 ≤ pop ρ i * pop ρ j := by
  obtain ⟨v,e⟩ := gram h
  rw [pop,pop,e,e,e,dot_self,dot_self,Complex.ofReal_re,Complex.ofReal_re,mul_comm,
    ← Complex.normSq_eq_norm_sq]
  exact Readout.cauchy _ _

theorem occupied (h : State ρ) (g : ρ i j ≠ 0) : 0 < pop ρ i ∧ 0 < pop ρ j := by
  have e : 0 < pop ρ i * pop ρ j :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr g)) (cauchy h i j)
  exact ⟨pos_of_mul_pos_left e (diagonal h j).2,pos_of_mul_pos_right e (diagonal h i).2⟩

theorem some_live (h : State ρ) : ∃ i, 0 < pop ρ i := by
  by_contra! e
  have b := sum_nonpos (s:=univ) fun i _ => e i
  rw [total h] at b
  norm_num at b

theorem twins_pop (h : State ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool) (x : Z × Z) :
    pop (twins F ρ t s f) x = pop ρ x.1 * pop ρ x.2 := by
  obtain ⟨i,j⟩ := x
  rw [pop,ExchangeRead.diagonal,(diagonal h i).1,(diagonal h j).1,Complex.re_ofReal_mul,
    Complex.ofReal_re]

end ClockNetwork.Frozen
