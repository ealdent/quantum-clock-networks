import SplitMomentSum
import SplitMomentCell
import SplitMomentScale
import SplitLimitMean
import VariationCell

/-! # A positive limiting covariance for every nonzero smooth lapse -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

def V : ℝ := Classical.choose Peak.kinetic_variance
theorem V_pos : 0 < V := (Classical.choose_spec Peak.kinetic_variance).1

theorem V_spec (n : ℕ) (s : Site n) :
    gram 1 (((expand n kinetic s).wick (Peak.F n) * (expand n kinetic s).wick (Peak.F n)) 1) =
        (V:ℂ) :=
  (Classical.choose_spec Peak.kinetic_variance).2 n s

def variance (f : R) : ℝ := V * avg (f*f)

theorem avg_strict {f : R} (hf : f ≠ 0) : 0 < avg (f*f) := by
  obtain ⟨x,h⟩ : ∃ x, eval x f ≠ 0 := by
    by_contra! h
    exact hf (eval_ext fun x => by rw [map_zero]; exact h x)
  exact avg_pos_of_point _ (fun y => by rw [map_mul]; exact mul_self_nonneg _) x
    (by rw [map_mul]; exact mul_self_pos.mpr h)

theorem variance_pos {f : R} (hf : f ≠ 0) : 0 < variance f :=
  mul_pos V_pos (avg_strict hf)

def avg2 (f : R) (j : ℕ) : ℝ := mean (W.index j) (sample (W.index j) (f*f))

theorem avg2_limit (f : R) : Tendsto (avg2 f) atTop (𝓝 (avg (f*f))) :=
  (Joint.const (f*f)).mean_limit.comp W.index_top

theorem avg2_eq (f : R) (j : ℕ) : (avg2 f j:ℂ) = (count (W.index j):ℂ)⁻¹ *
    ∑ x, (sample (W.index j) f x : ℂ)^2 := by
  simp only [avg2,mean_eq,sample,map_mul,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_sum,sq]

theorem error (u v : CellPoly) (f : R) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ j,
    ‖gram u ((A f j * A f j) v) - (avg2 f j:ℂ) * ((V:ℂ)*gram u v)‖ ≤
      M^2 * (729 * (C / (side j:ℝ)) + C / count (W.index j)) := by
  obtain ⟨M,hM,hm⟩ := sample_bound f
  obtain ⟨B,hB,h⟩ := second_cells u v V V_spec
  refine ⟨B,M,hB,hM,fun j => ?_⟩
  rw [avg2_eq,←Cloud.test_apply]
  unfold A
  rw [square_sum]
  refine average_bound _ (fun x y => gram u ((cell j x * cell j y) v)) _
    (div_nonneg hB.le (Nat.cast_nonneg _)) hB.le ?_ (h j)
  intro x
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hm _ _

#print axioms V_pos
#print axioms V_spec
#print axioms avg_strict
#print axioms variance_pos
#print axioms avg2_limit
#print axioms avg2_eq
#print axioms error

end ADM.Split.Moment
