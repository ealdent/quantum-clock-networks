import TorusQuadrature
import TorusSignalGauss
import TorusRead

/-! # Two centered real quadrature polynomials on the full Gaussian label space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Quadrature
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open Signal (Good)

def scaleTest (A B : ℝ) (y : ℝ) := A * (y^2 - 1/2) + B * (y^4 - 3/4)

theorem scaleTest_measurable (A B : ℝ) : Measurable (scaleTest A B) := by
  unfold scaleTest
  fun_prop

theorem scaleTest_good (A B : ℝ) (i : AllMode) :
    Good (fun z => scaleTest A B (Y i z)) :=
  ((Good.const A).mul (((Good.im i).pow 2).sub (Good.const _))).add
    ((Good.const B).mul (((Good.im i).pow 4).sub (Good.const _)))

theorem scaleTest_integrable (A B : ℝ) (i : AllMode) :
    Integrable (fun z => scaleTest A B (Y i z)) (law AllMode) :=
  (scaleTest_good A B i).int

theorem scaleTest_bounded_mul (A B : ℝ) (i : AllMode) {f : Labels → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Integrable (fun z => scaleTest A B (Y i z)*f z) (law AllMode) := by
  have h := (scaleTest_integrable A B i).bdd_mul hf.aestronglyMeasurable
    ⟨C,fun z => by rw [Real.norm_eq_abs]; exact hC _⟩
  simpa only [mul_comm] using h

namespace Scale
def occ (i : AllMode) (n : ℕ) : AllOcc := Multiset.replicate n i

theorem occ_iff (i : AllMode) (n k : ℕ) : occ i n = occ i k ↔ n = k := by
  refine ⟨fun e => ?_,fun e => congrArg (occ i) e⟩
  simpa only [occ,Multiset.card_replicate] using congrArg Multiset.card e

theorem fac_occ (i : AllMode) (n : ℕ) : factorials (occ i n) = (n.factorial : ℝ) := by
  cases n with
  | zero => simp [occ,factorials]
  | succ n =>
    have h : (occ i (n+1)).toFinset = {i} := by
      ext k
      simp only [occ,Multiset.mem_toFinset,Multiset.mem_replicate,Finset.mem_singleton,
        ne_eq,Nat.succ_ne_zero,not_false_eq_true,true_and]
    rw [factorials,h,Finset.prod_singleton,occ,Multiset.count_replicate_self]

theorem coeff_occ (i : AllMode) (n : ℕ) (z : Labels) :
    coeff (occ i n) z = z i ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  rw [coeff,fac_occ,Bargmann.mono,occ,Multiset.map_replicate,Multiset.prod_replicate]

#print axioms scaleTest_integrable
#print axioms coeff_occ
end Scale
end ADM.Quantum.AntiWick.Infinite.Quadrature
