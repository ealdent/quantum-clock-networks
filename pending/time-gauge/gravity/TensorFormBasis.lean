import TensorFormBessel
import LatticeTTBasisBase

/-! # An orthonormal family of gauge-invariant tensor coordinates in three dimensions -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

def vector (i : Index) := mode i.1.val (pol i.1.val i.2.1) (shift i.2.2)

theorem basis : Orthonormal vector := by
  constructor
  · intro i
    exact normalized (forward_ne i.1.property) (pol_norm (forward_ne i.1.property) _) _
  · rintro ⟨p,i,j⟩ ⟨q,s,t⟩ ne
    by_cases h : p = q
    · subst q
      have hp := forward_ne p.property
      change pairing (mode p.val (pol p.val i) (shift j))
        (mode p.val (pol p.val s) (shift t)) = 0
      rw [pairing_mode hp,pol_pair hp]
      by_cases he : i = s
      · subst s
        have h : j ≠ t := by rintro rfl; exact ne rfl
        fin_cases j <;> fin_cases t <;>
          simp [shift,Real.cos_neg,Real.cos_pi_div_two] at h ⊢
      · simp [he]
    · exact pairing_other (fun e => h (Subtype.ext e)) (no_reverse p q) _ _ _ _

theorem eigen (i : Index) : operator (vector i) = K i ^ 2 • vector i := by
  rw [operator,vector,K,LinearMap.smul_apply,
    potential_hessian _ (pol_tt (forward_ne i.1.property) _),smul_smul,freq_sq]
  congr 1
  ring

def amplitude (i : Index) : Fields J →ₗ[ℝ] ℝ := pairing (vector i)

theorem gauge_zero (i : Index) (X : Vec R) (u s : R) :
    amplitude i ((tangent X).X (flat 0) + pack (u • delta,s)) = 0 := by
  have h := forward_ne i.1.property
  rw [map_add,amplitude,vector,shift_zero h (pol_tt h _),trace_zero (pol_tt h _),add_zero]

theorem on_mode (i : Index) {p : Lattice} (h : p = i.1.val) (A : Tensor ℝ) (r : ℝ) :
    amplitude i (mode p A r) =
      pair (pol i.1.val i.2.1) A * Real.cos (shift i.2.2 - r)/2 := by
  rw [h]
  exact pairing_mode (forward_ne i.1.property) _ _ _ _

theorem fourth_fin (w : Fields J) (s : Finset Index) :
    ∑ i ∈ s, K i ^ 4 * (amplitude i w)^2 ≤ control w := weighted_fin basis eigen w s

theorem fourth (w : Fields J) : Summable (fun i => K i ^ 4 * (amplitude i w)^2) :=
  summable_of_sum_le (fun _ => mul_nonneg (by positivity) (sq_nonneg _)) (fourth_fin w)

theorem fourth_sum (w : Fields J) : ∑' i, K i ^ 4 * (amplitude i w)^2 ≤ control w :=
  (fourth w).tsum_le_of_sum_le (fourth_fin w)

#print axioms basis
#print axioms eigen
#print axioms gauge_zero
#print axioms fourth_sum

end ADM.Quantum.TensorForm
