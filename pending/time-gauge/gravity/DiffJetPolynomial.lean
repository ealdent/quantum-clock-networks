import DiffJetSymmetry
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Data.Fintype.Perm

/-! # Finite multivariate Taylor polynomials at arbitrary base points -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k n : ℕ} {x : E} {f g : E → F}

def series (k : ℕ) (f : E → F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun i => if i ≤ k then (i.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ i f x else 0

theorem series_finite (k : ℕ) (f : E → F) (x : E) (i : ℕ) (hi : k+1 ≤ i) :
    series k f x i = 0 := if_neg (by omega)

theorem series_polynomial (k : ℕ) (f : E → F) (x : E) :
    CPolynomialOn ℝ (series k f x).sum Set.univ := by
  intro y _
  exact ((series k f x).hasFiniteFPowerSeriesOnBall_of_finite (series_finite k f x)).cpolynomialAt_of_mem (by rw [Metric.emetric_ball_top]; trivial)

/-- The argument z is an absolute point. -/
def cut (k : ℕ) (f : E → F) (x z : E) := (series k f x).sum (z-x)

theorem cut_apply (k : ℕ) (f : E → F) (x z : E) :
    cut k f x z = ∑ i ∈ range (k+1),
      (i.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ i f x (fun _ => z-x) := by
  rw [cut,(series k f x).sum_of_finite (series_finite k f x),FormalMultilinearSeries.partialSum]
  apply sum_congr rfl
  intro i hi
  rw [series,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
  rfl

theorem cut_smooth (k : ℕ) (f : E → F) (x : E) {m : WithTop ℕ∞} :
    ContDiff ℝ m (cut k f x) := by
  have h : ContDiff ℝ m (series k f x).sum := contDiff_iff_contDiffAt.mpr
    (fun y => (series_polynomial k f x y (Set.mem_univ _)).contDiffAt)
  exact h.comp (contDiff_id.sub contDiff_const)

theorem cut_derivative (k : ℕ) (f : E → F) (x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (cut k f x) x v =
      ∑ σ : Equiv.Perm (Fin n), series k f x n (v ∘ σ) := by
  unfold cut
  rw [iteratedFDeriv_comp_sub,sub_self]
  exact ((series k f x).hasFiniteFPowerSeriesOnBall_of_finite (series_finite k f x)).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum (series_polynomial k f x).analyticOn v

theorem cut_same (h : ContDiffAt ℝ k f x) : Same k x (cut k f x) f := by
  intro n hn
  ext v
  rw [cut_derivative]
  have e (σ : Equiv.Perm (Fin n)) :
      series k f x n (v ∘ σ) = (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f x v := by
    rw [series,if_pos hn,ContinuousMultilinearMap.smul_apply,symmetric
      (h.of_le (by exact_mod_cast hn))]
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero),one_smul]

theorem cut_higher (f : E → F) (x : E) (hn : k < n) :
    iteratedFDeriv ℝ n (cut k f x) x = 0 := by
  ext v
  rw [cut_derivative]
  simp only [series_finite k f x n hn,ContinuousMultilinearMap.zero_apply,sum_const_zero]

theorem Same.cut_eq (h : Same k x f g) : cut k f x = cut k g x := by
  funext z
  rw [cut_apply,cut_apply]
  apply sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

#print axioms cut_apply
#print axioms cut_smooth
#print axioms cut_same
#print axioms cut_higher
#print axioms Same.cut_eq
end ADM.DiffJet
