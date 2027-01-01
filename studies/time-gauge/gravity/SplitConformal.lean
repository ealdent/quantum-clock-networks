import SplitConformalLocal

/-! # Exact curvature response at a conformal metric with arbitrary momentum -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

open Conformal

def conformal (w : Cell n → ℝ) (p : Cell n → Tensor ℝ) : Raw n :=
  fun a => if a.2.2 then p a.1 a.2.1.1 a.2.1.2
    else w a.1 * delta a.2.1.1 a.2.1.2

theorem conformal_scale (w : Cell n → ℝ) (p : Cell n → Tensor ℝ) (s : Cell n) :
    MetricScale s (conformal w p) (diagStep n) (w s) := by
  intro i j
  simp only [q, symField, read_mul, read_half, read_add, id_eq, read_letter, conformal, diagStep,
    Bool.false_eq_true, ↓reduceIte]
  ring

theorem integrated_mixed (z u v : Raw n) (e : E) (a b : ℝ) :
    (grid n e).eval (line (line z v b) u a) -
      (grid n e).eval (line z u a) - (grid n e).eval (line z v b) + (grid n e).eval z =
        (count n)⁻¹ * ∑ s, mixed s z e (a • u) (b • v) := by
  rw [double_line]
  change (grid n e).eval (z + (a • u + b • v)) -
    (grid n e).eval (z + a • u) - (grid n e).eval (z + b • v) + _ = _
  simp only [grid, Block.eval_scale, Block.eval_collect, block_eval, mixed,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]

private theorem spike_sample (g : Cell n → ℝ) (x : Cell n) :
    ∑ s, g s * spike x s = g x := by
  simp [spike]

/-- The mixed difference is exactly bilinear at finite pulse amplitudes.
It depends on the symmetric metric alone, even for raw nonsymmetric data. -/
theorem conformal_mixed_value (hn : 20 ≤ n) (f : R) (x : Cell n)
    (z : Raw n) (w : Cell n → ℝ) (hz : ∀ s, MetricScale s z (diagStep n) (w s)) (a b : ℝ) :
    (grid n (normal f)).eval (line (line z (pulse (jump x)) b) (pulse x) a) -
      (grid n (normal f)).eval (line z (pulse x) a) -
      (grid n (normal f)).eval (line z (pulse (jump x)) b) + (grid n (normal f)).eval z =
        (3/16:ℝ) / (count n * mesh n ^ 2) *
          (sample n f (walk x 1) * w (walk x 1)^6 + sample n f (walk x 2) * w (walk x 2)^6)
          * a * b := by
  rw [integrated_mixed]
  have h (s : Cell n) := mixed_jump hn s x f z (w s) (hz s) a b
  simp only [h, mul_add, Finset.sum_add_distrib]
  rw [spike_sample, spike_sample]
  have hm := mesh_pos n
  have hc := count_pos n
  field_simp

theorem conformal_mixed_eval (hn : 20 ≤ n) (f : R) (x : Cell n)
    (z : Raw n) (w : Cell n → ℝ) (hz : ∀ s, MetricScale s z (diagStep n) (w s)) :
    (traced (pulse (jump x)) (traced (pulse x) (grid n (normal f)))).eval z =
      (3/16:ℝ) / (count n * mesh n ^ 2) *
        (sample n f (walk x 1) * w (walk x 1)^6 + sample n f (walk x 2) * w (walk x 2)^6) :=
  traced_mixed _ _ _ _ _ (conformal_mixed_value hn f x z w hz)

theorem conformal_mixed (hn : 20 ≤ n) (f : R) (x : Cell n)
    (w : Cell n → ℝ) (p : Cell n → Tensor ℝ) :
    (traced (pulse (jump x)) (traced (pulse x) (grid n (normal f)))).eval (conformal w p) =
      (3/16:ℝ) / (count n * mesh n ^ 2) *
        (sample n f (walk x 1) * w (walk x 1)^6 + sample n f (walk x 2) * w (walk x 2)^6) :=
  conformal_mixed_eval hn f x _ w (conformal_scale w p)

#print axioms conformal
#print axioms conformal_scale
#print axioms integrated_mixed
#print axioms conformal_mixed_value
#print axioms conformal_mixed_eval
#print axioms conformal_mixed

end ADM.Split.FlatPair
