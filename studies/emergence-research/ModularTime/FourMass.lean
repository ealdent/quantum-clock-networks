import ModularTime.TwinMass

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

variable {q : Fin 4 → ℝ}

theorem first_pair (h : P.twin) (u : null P.line q) :
    q 0 = q 1 ∧ q 2 = q 3 := by
  obtain ⟨r,k⟩ := null_phase u
  rw [Fin.sum_univ_four] at r k
  simp [line,P.pair h,P.opposite_cos h] at r
  simp [line,P.pair h,P.opposite_sin h] at k
  have m : q 2 = q 3 := by
    apply mul_right_cancel₀ (P.separated_phase h).ne'
    linarith
  rw [m] at r
  exact ⟨by linarith,m⟩

theorem no_loss (h : P.twin) (u : null P.line q) (n : ∑ i, q i = 1)
    (v : ∑ i, q i * P.line i ^ 2 = P.T * mean P.line q)
    (i : Fin 4) : q i ≠ 0 := by
  obtain ⟨l,b⟩ := P.first_pair h u
  rw [Fin.sum_univ_four,l,b] at n
  rw [mean,Fin.sum_univ_four,Fin.sum_univ_four] at v
  simp [line,l,b] at v
  have e := P.dpos
  have k := P.Tpos
  have a : q 1 ≠ 0 := by
    intro z
    rw [z,show q 3 = 1/2 by linarith] at v
    nlinarith [sq_pos_of_pos k,sq_pos_of_pos e]
  have c : q 3 ≠ 0 := by
    intro z
    rw [z,show q 1 = 1/2 by linarith] at v
    nlinarith [mul_pos e (sub_pos.mpr P.gap)]
  fin_cases i <;> simp [l,b,a,c]

def masses (x q : I → ℝ) (j : Fin 4) := ∑ i, if x i = P.line j then q i else 0

omit [DecidableEq I] in
theorem preserve {x q : I → ℝ} (a : ∀ i, 0 ≤ x i) (b : ∀ i, x i ≤ 2*P.T)
    (h : ∀ i, q i ≠ 0 → P.slack (x i) = 0) (F : ℝ → ℝ) :
    ∑ j, P.masses x q j * F (P.line j) = ∑ i, q i * F (x i) := by
  simp only [masses,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases t : q i = 0
  · simp [t]
  obtain ⟨j,m⟩ : ∃ j, x i = P.line j := by
    rcases (P.equality (a i) (b i)).mp (h i t) with w|w|w|w
    · exact ⟨0,w⟩
    · exact ⟨1,w⟩
    · exact ⟨2,w⟩
    · exact ⟨3,w⟩
  rw [sum_eq_single j]
  · rw [if_pos m,m]
  · intro k _ e
    have y : x i ≠ P.line k := by rw [m];exact P.unique.ne e.symm
    simp [y]
  simp

end Arc

end Bandwidth

end ModularTime.Krylov
end
