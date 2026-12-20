import Formal.ClockDateReaderBinary

/-!
Sum over the full confusion matrix. The diagonal correction cancels the total column mass, leaving an average-error lower bound for every POVM.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}


theorem pair (h : Reservoir.POVM M) (q : ∀ i, State (U i)) (p : 0 ≤ c)
    (v : ∀ i, Ceiling c (U i)) (i j : I) :
    c*(if i = j then 0 else (U i * U j).trace.re) ≤
    2*(mistake M U i + probability (M i) (U j) - if i = j then 1 else 0) := by
  by_cases x : i = j
  · rw [if_pos x,if_pos x,mistake,x]
    linarith
  rw [if_neg x,if_neg x,sub_zero]
  exact binary (h.1 i) p (q i) (q j) (v i) (v j)

theorem needed (h : Reservoir.POVM M) (q : ∀ i, State (U i)) (p : 0 ≤ c)
    (v : ∀ i, Ceiling c (U i)) :
    c * TickLimit.cross U ≤ 2*(Fintype.card I:ℝ)*errors M U := by
  have z := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => pair h q p v i j
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,sum_const,
    card_univ,nsmul_eq_mul] at z
  rw [sum_comm (f:=fun i j => probability (M i) (U j))] at z
  simp only [column h (q _),sum_const,card_univ,nsmul_eq_mul,add_sub_cancel_right] at z
  rw [TickLimit.cross,errors,mul_assoc]
  exact z

theorem general (h : Reservoir.POVM M) (q : ∀ i, State (U i)) :
    TickLimit.cross U ≤ 2*(Fintype.card I:ℝ)*errors M U := by
  simpa only [one_mul] using needed h q zero_le_one (fun i => trivial (q i))

end ClockNetwork.DateReader
