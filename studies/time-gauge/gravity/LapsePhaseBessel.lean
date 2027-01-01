import LapsePhaseRow

/-! # Bessel bound for an arbitrary dual field in the local phase window -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

variable (t : Turn) (i : Fin 3) (e : R)

def sectionSum (W : R) (f : ℕ → R) (S : Finset ℕ) (b : ℕ → ℝ) : R :=
  ∑ n ∈ S, b n • (W * f n)

theorem expansion (W : R) (f : ℕ → R) (S : Finset ℕ) (b : ℕ → ℝ) :
    avg (sectionSum W f S b * sectionSum W f S b) =
      ∑ n ∈ S, ∑ m ∈ S, b n * b m * avg ((W^2) * (f n * f m)) := by
  simp only [sectionSum,Finset.sum_mul,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    show W * f m * (W * f n) = W^2 * (f n * f m) by ring,smul_eq_mul,smul_eq_mul]
  ring

theorem synth (S : Finset ℕ) (b : ℕ → ℝ) :
    let X := sectionSum (window t i e) (co t) S b
    let Y := sectionSum (window t i e) (si t) S b
    avg (X*X) + avg (Y*Y) ≤ (∑ n ∈ S, b n ^ 2) * ceiling t i e := by
  dsimp only
  rw [expansion,expansion]
  simpa only [gram,cosDiff,mul_add,map_add,Finset.sum_add_distrib] using bilinear t i e S b

theorem bessel (A : R →ₗ[ℝ] ℝ) {B : ℝ} (hA : ∀ p, (A p)^2 ≤ B^2 * avg (p*p))
    (S : Finset ℕ) {f : ℕ → R} (hf : f = co t ∨ f = si t) :
    (∑ n ∈ S, A (window t i e * f n) ^ 2) ≤ ceiling t i e * B^2 := by
  let b n := A (window t i e * f n)
  let p := sectionSum (window t i e) f S b
  have h : A p = ∑ n ∈ S, b n ^ 2 := by
    simp only [p,sectionSum,map_sum,map_smul,smul_eq_mul,b,pow_two]
  have hp : avg (p*p) ≤ (∑ n ∈ S, b n ^ 2) * ceiling t i e := by
    have ha (q : R) : 0 ≤ avg (q*q) := (Motion.L_sq q) ▸ sq_nonneg _
    have he := synth t i e S b
    unfold p
    rcases hf with h | h
    · rw [h]
      exact (le_add_of_nonneg_right (ha _)).trans he
    · rw [h]
      exact (le_add_of_nonneg_left (ha _)).trans he
  have hh := (hA p).trans (mul_le_mul_of_nonneg_left hp (sq_nonneg B))
  rw [h,pow_two (∑ n ∈ S, b n ^ 2)] at hh
  by_cases hc : 0 < ∑ n ∈ S, b n ^ 2
  · exact le_of_mul_le_mul_left (hh.trans_eq (by unfold b; ring)) hc
  exact (le_of_not_gt hc).trans (mul_nonneg (ceiling_nonneg _ _ _) (sq_nonneg _))
#print axioms expansion
#print axioms synth
#print axioms bessel

end ADM.LapseShell.Phase
