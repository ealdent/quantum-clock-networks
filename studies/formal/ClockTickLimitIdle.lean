import Formal.ClockTickLimitProjectors

/-!
Complete the projectors on unused basis vectors by assigning the idle subspace to one chosen label. It has zero weight on every specified reading.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


def idle (U : I → Mat Z) : Mat Z := 1 - ∑ i, block U i
def completed (U : I → Mat Z) (o i : I) := block U i + if o = i then idle U else 0

theorem silent (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (i : I) : idle U * U i = 0 := by
  rw [idle,sub_mul,one_mul,sum_mul,sum_eq_single_of_mem i (mem_univ _),fixes h g b,sub_self]
  exact fun _ _ e => misses g e

theorem idle_left (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (i : I) : idle U * block U i = 0 := by
  rw [block,commute g b i,← Matrix.mul_assoc,silent h g b,zero_mul]

theorem idle_symmetric (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U)) :
    (idle U).IsHermitian := by
  change (idle U).conjTranspose = _
  simp only [idle,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_sum,
    (symmetric h g b _).eq]

theorem complete (U : I → Mat Z) (o : I) : ∑ i, completed U o i = 1 := by
  simp only [completed,sum_add_distrib,sum_ite_eq,mem_univ,if_true,idle,add_sub_cancel]

theorem sharp (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (o i : I) : (completed U o i).IsHermitian ∧
      completed U o i * completed U o i = completed U o i := by
  have k := symmetric h g b i
  have t := projects h g b i
  rw [completed]
  split
  · have u := idle_symmetric h g b
    have a := idle_left h g b i
    have e := ExchangeLimit.reverse u k a
    have j : idle U * idle U = idle U := by
      conv_lhs => rhs;rw [idle]
      rw [mul_sub,mul_one,mul_sum,sum_eq_zero (fun _ _ => idle_left h g b _),sub_zero]
    exact ⟨k.add u,by rw [add_mul,mul_add,mul_add,t,e,a,j,add_zero,zero_add]⟩
  rw [add_zero]
  exact ⟨k,t⟩

end ClockNetwork.TickLimit
