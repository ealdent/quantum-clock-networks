import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import SignalInfo.Extension.Deficiency

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {X Y : CMat E}

theorem traceFun (x : X.PosSemidef) (y : Y.PosSemidef) (f : ℝ → ℝ) :
    (X * cfc f Y).trace.re =
      ∑ j, row (y.isHermitian.eigenvectorUnitary.valᴴ * x.isHermitian.eigenvectorUnitary.val)
        x.isHermitian.eigenvalues j * f (y.isHermitian.eigenvalues j) := by
  rw [y.isHermitian.cfc_eq]
  change (X * inBasis y.isHermitian.eigenvectorUnitary (f ∘ y.isHermitian.eigenvalues)).trace.re = _
  simp only [inBasis,pin,rowOf x,Complex.ofReal_re,Function.comp_apply]

def logCut (r x : ℝ) := Real.log (max r x)
def approxD (r : ℝ) (X Y : CMat E) :=
  (cfc (fun t : ℝ => t * Real.log t) X).trace.re -
  (X * cfc (logCut r) Y).trace.re - X.trace.re + Y.trace.re

theorem regularize (x : X.PosSemidef) (y : Y.PosSemidef)
    (s : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) (r : ℝ) :
    approxD r X Y ≤ relative x y ∧
    ((∀ j, y.isHermitian.eigenvalues j ≠ 0 → r ≤ y.isHermitian.eigenvalues j) →
      approxD r X Y = relative x y) := by
  let w := row (y.isHermitian.eigenvectorUnitary.valᴴ * x.isHermitian.eigenvectorUnitary.val)
    x.isHermitian.eigenvalues
  let b := y.isHermitian.eigenvalues
  have t (j : E) (z : b j = 0) : w j = 0 :=
    sum_eq_zero fun i _ => weightsSupport x y s (i,j) z
  have f : (cfc (fun t : ℝ => t * Real.log t) X).trace.re = -vNEntropy x.isHermitian := by
    rw [x.isHermitian.cfc_eq]
    change (inBasis x.isHermitian.eigenvectorUnitary
      (fun i => x.isHermitian.eigenvalues i * Real.log (x.isHermitian.eigenvalues i))).trace.re = _
    rw [traceBasis,Complex.ofReal_re,vNEntropy,neg_neg]
  have l : cfc Real.log Y = logSupport y := by rw [y.isHermitian.cfc_eq]; rfl
  rw [approxD,relative,f,← l,traceFun x y,traceFun x y]
  constructor
  · refine add_le_add (sub_le_sub (sub_le_sub le_rfl ?_) le_rfl) le_rfl
    refine sum_le_sum fun j _ => ?_
    by_cases z : b j = 0
    · change w j * _ ≤ w j * _
      rw [t j z,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_le_of_ne (y.eigenvalues_nonneg j) (Ne.symm z)) (le_max_right r _))
      (row_ge _ x.eigenvalues_nonneg j)
  · intro h
    have e (j : E) : w j * logCut r (b j) = w j * Real.log (b j) := by
      by_cases z : b j = 0
      · rw [t j z,zero_mul,zero_mul]
      rw [logCut,max_eq_right (h j z)]
    rw [show (∑ j, w j * logCut r (b j)) = ∑ j, w j * Real.log (b j)
      from sum_congr rfl fun j _ => e j]

end SignalRead.Extension
