import Formal.ClockReservoirComplement

/-!
Correct all outcomes simultaneously. Each correction is
positive and their total exactly fills the normalization
deficit of the attenuated measurement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

open Selection
variable {I : Type} [Fintype I]
variable {m : ℕ} [NeZero m] (t : ℝ) (u : 0 ≤ t) (v : t ≤ 1)
variable (M : Operator I)
def restore (m : ℕ) := (share t m:ℂ) • M + (dust t m:ℂ) • complement M

omit [NeZero m] in
theorem corrected (x : I → ℂ) :
    mean (restore t M m) x =
      share t m * mean M x + dust t m * (weight x - diagMean M x) := by
  rw [restore,mean,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    dot_add_r,dot_scale_r,dot_scale_r,Complex.add_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,← backup]
  rfl

omit [NeZero m] in
theorem sym_restore (h : Effect M) : SymmetricOp (restore t M m) := by
  intro x y
  simp only [restore,LinearMap.add_apply,LinearMap.smul_apply,dot_add_r,Universal.dot_plus,
    dot_scale_r,dot_scale_l,Complex.conj_ofReal,h.herm x y,(positive_backup M h).herm x y]

variable (Q : ZMod m → Operator I) (p : POVM Q)
include v p
theorem restored_total : ∑ k, restore t (Q k) m = 1 := by
  simp only [restore,sum_add_distrib,← smul_sum,p.2,total_backup Q p,smul_smul,← add_smul]
  have c := balance (m:=m) t v
  have a : share t m + dust t m * (m-1:ℝ) = 1 := by
    unfold signal dust at *
    linarith only [c]
  rw [← Complex.ofReal_mul,← Complex.ofReal_add,a,Complex.ofReal_one,one_smul]

theorem corrected_measurement : POVM (fun k => restore t (Q k) m) := by
  apply assembled _ (fun k => sym_restore t _ (p.1 k))
  · intro k x
    rw [corrected,← backup]
    exact add_nonneg (mul_nonneg (share_iv _ v).1.le ((p.1 k).lower x))
      (mul_nonneg (dust_nn _ v) ((positive_backup _ (p.1 k)).lower x))
  intro x y
  rw [← Monitor.matrix_sum,restored_total _ v _ p,Module.End.one_apply]

end ClockNetwork.Reservoir
