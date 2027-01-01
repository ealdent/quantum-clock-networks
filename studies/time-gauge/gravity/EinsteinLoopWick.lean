import EinsteinLoopDivergence
import DeSitterWickMask

/-! # The actual finite time-ordered product in the Wick domain -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable (e : Catalog) (c u : ℝ) (f : ℝ → ℂ) (K : Finset Site)

/-- Interaction at r, freely pulled back to the fixed reference core at u. -/
def insertion (r : ℝ) : Module.End ℂ (↥(Wick.core e c u)) :=
  (f r * (Complex.I * size c r)) • Wick.finiteOp e c u (Wick.instantaneous e c r) K

theorem inserted (r : ℝ) (x : Wick.core e c u) :
    (insertion e c u f K r x).val =
      (f r * (Complex.I * size c r)) • Wick.interaction e c u r K x := by
  rw [Wick.interaction_eq]
  rfl

theorem inserted_vacuum (r : ℝ) :
    (insertion e c u f K r (Wick.vacuum e c u)).val = integrand e c u f K r := by
  rw [inserted,Wick.interaction,Wick.vacuum,Wick.carry_test,integrand]
  have he : Wick.truncate e c r (Wick.instantaneous e c r) K
      (Wick.test e c r (Wick.vacant e)) = cutVector e c r K :=
    Subtype.ext (Wick.vacuum_instant e c r K)
  rw [he]

theorem insert_skew (hr : ∀ r, conj (f r) = f r) (r : ℝ) (x y : Wick.core e c u) :
    ⟪x.val,(insertion e c u f K r y).val⟫_ℂ =
      -⟪(insertion e c u f K r x).val,y.val⟫_ℂ := by
  rw [inserted,inserted,Wick.interaction_eq,Wick.interaction_eq,inner_smul_right,
    inner_smul_left,Wick.truncate_symmetric e c u (Wick.instantaneous e c r) (Wick.instant_hermitian e c r)]
  simp only [map_mul,hr,Complex.conj_I,Complex.conj_ofReal]
  ring

def correlation (r v : ℝ) :=
  ⟪(Wick.vacuum e c u).val,
    (insertion e c u f K r (insertion e c u f K v (Wick.vacuum e c u))).val⟫_ℂ

theorem integrand_pair (r v : ℝ) :
    ⟪integrand e c u f K r,integrand e c u f K v⟫_ℂ =
    ∑ g ∈ cutoff e K, 2 * conj (drive e c f g.val r) * drive e c f g.val v := by
  classical
  rw [integrand_eq,integrand_eq,sum_inner]
  apply Finset.sum_congr rfl
  intro g hg
  rw [inner_sum,Finset.sum_eq_single_of_mem g hg]
  · let B := fun l : Ordered e => drive e c f l.val v
    change ⟪drive e c f g.val r • (g.val.excited e c u - g.val.opposite e c u),
      Burst.term e c u B g⟫_ℂ = _
    rw [inner_smul_left,inner_sub_left,Burst.inner_positive,Burst.inner_negative,if_pos rfl,
      if_pos rfl]
    unfold B
    ring
  · intro k _ hk
    let B := fun l : Ordered e => drive e c f l.val v
    change ⟪drive e c f g.val r • (g.val.excited e c u - g.val.opposite e c u),
      Burst.term e c u B k⟫_ℂ = _
    rw [inner_smul_left,inner_sub_left,Burst.inner_positive,Burst.inner_negative,if_neg hk.symm,
      if_neg hk.symm,sub_zero,mul_zero]

theorem correlation_eq (hr : ∀ r, conj (f r) = f r) (r v : ℝ) :
    correlation e c u f K r v =
      -(∑ g ∈ cutoff e K, 2 * conj (drive e c f g.val r) * drive e c f g.val v) := by
  rw [correlation,insert_skew _ _ _ _ _ hr,inserted_vacuum,inserted_vacuum,integrand_pair]

#print axioms inserted_vacuum
#print axioms insert_skew
#print axioms correlation_eq
end ADM.Quantum.HJ.TensorCubic.Loop
