import Formal.ClockInterveneEvidenceLattice

/-! A single stationary comparison for every positive event. Only the second moment of integer energy labels is needed, with no minimum population on any level. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
variable [Fintype A] {R : Table A}

def moment (R : Table A) (x : A → ℝ) := ∑ i, x i ^ 2 * (R i i).re

theorem normalized (s : State R) : ∑ i, (R i i).re = 1 := by
  rw [← re_sum]
  exact (congrArg Complex.re s.one).trans one_re

theorem numerator (s : State R) (x : A → ℝ) (r c : ℝ) :
    ∑ i, (c * penalty r (x i)) * (R i i).re = c * (1 + moment R x / r^2) := by
  rw [moment,div_eq_mul_inv,sum_mul,← normalized s,mul_add,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold penalty; ring

theorem variance (s : State R) {H : A → ℝ} (a : A → Fin n)
    (g : ∀ i j, a i = a j → R i j ≠ 0 → H i = H j) {r z : ℝ} (h : 1/2 ≤ r)
    (v : moment R (fun i => (a i).val-z) ≤ r^2) :
    ∃ S, State S ∧ Invariant H S ∧ covers R S (8*r) := by
  letI := nonempty s
  letI : Nonempty (Fin n) := Nonempty.map a inferInstance
  let f := fun i : Fin n => penalty r (i.val-z)
  let c := ∑ i, (f i)⁻¹
  have u (i : Fin n) : 0 < f i := positive_penalty _ _
  have y : 0 < c :=
    sum_pos (fun i _ => inv_pos.mpr (u i)) univ_nonempty
  have e : ∑ i, (c*f i)⁻¹ = 1 := by
    simp only [mul_inv,← mul_sum]
    exact inv_mul_cancel₀ y.ne'
  obtain ⟨S,d,b,k⟩ := weighted s a (fun i => mul_pos y (u i)) e g
  refine ⟨S,d,b,monotone k d.gram ?_⟩
  unfold f
  rw [numerator s (fun i => (a i).val-z)]
  have t : moment R (fun i => (a i).val-z) / r^2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos (by linarith : 0 < r))).mpr v
  have j : c ≤ 4*r := lattice h z n
  nlinarith
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
