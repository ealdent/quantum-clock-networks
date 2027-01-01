import SplitFlatPairValue

/-! # A nonzero mixed curvature coefficient at flat positive data -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

private theorem line_zero {ι : Type} (z v : ι → ℝ) : line z v 0 = z := by
  funext i
  simp [line]

theorem traced_mixed {ι : Type} (P : Block ι) (z v w : ι → ℝ) (C : ℝ)
    (h : ∀ a b, P.eval (line (line z w b) v a) - P.eval (line z v a) -
      P.eval (line z w b) + P.eval z = C * a * b) :
    (traced w (traced v P)).eval z = C := by
  have hf (b : ℝ) :
      (traced v P).eval (line z w b) - (traced v P).eval z = C*b := by
    have ha : HasDerivAt (fun a => P.eval (line (line z w b) v a) - P.eval (line z v a) -
        P.eval (line z w b) + P.eval z)
        ((traced v P).eval (line z w b) - (traced v P).eval z) 0 := by
      simpa only [line_zero] using
        (((at_line (line z w b) v P 0).sub (at_line z v P 0)).sub_const
          (P.eval (line z w b))).add_const (P.eval z)
    simp only [h] at ha
    exact ha.unique (by simpa only [mul_one] using
      (((hasDerivAt_id' (0:ℝ)).const_mul C).mul_const b))
  have hb := (at_line z w (traced v P) 0).sub_const ((traced v P).eval z)
  simp only [hf,line_zero] at hb
  exact hb.unique (by simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul C)

/-- The derivative in each of the two distinct pulse directions, taken
on the full uniform ADM normal at the identity metric and zero momentum. -/
theorem mixed_eval (hn : 20 ≤ n) (x : Cell n) :
    (traced (pulse (jump x)) (traced (pulse x) (grid n (normal 1)))).eval (diagStep n) =
      (3/8:ℝ) / (count n * mesh n ^ 2) :=
  traced_mixed _ _ _ _ _ (mixed_value hn x)

theorem mixed_pos (hn : 20 ≤ n) (x : Cell n) :
    0 < (traced (pulse (jump x)) (traced (pulse x) (grid n (normal 1)))).eval (diagStep n) := by
  rw [mixed_eval hn]
  have hm := mesh_pos n
  have hc := count_pos n
  positivity

theorem flat_zero : (grid n (normal 1)).eval (diagStep n) = 0 := by
  have h (s : Cell n) : response s 0 = 0 := by
    rw [response,normal_flat _ _ rfl]
    simp [second,gradient,difference]
  rw [←perturb_zero,total_response,mean_eq]
  simp only [h,sum_const_zero,mul_zero]

/-- Along the common-amplitude line the difference with the two
single-pulse answers is exactly quadratic. -/
theorem pair_coefficient (hn : 20 ≤ n) (x : Cell n) :
    Lead (fun t =>
      (grid n (normal 1)).eval (line (diagStep n) (pulse x + pulse (jump x)) t) -
      (grid n (normal 1)).eval (line (diagStep n) (pulse x) t) -
      (grid n (normal 1)).eval (line (diagStep n) (pulse (jump x)) t))
      2 ((3/8:ℝ) / (count n * mesh n ^ 2)) := by
  have he (t : ℝ) :
      line (diagStep n) (pulse x + pulse (jump x)) t =
      line (line (diagStep n) (pulse (jump x)) t) (pulse x) t := by
    funext i
    simp only [line,Pi.add_apply]
    ring
  have hh (t : ℝ) := mixed_value hn x t t
  simp only [flat_zero,add_zero,mul_assoc] at hh
  simp only [he,hh]
  simpa only [one_mul,mul_one] using
    Lead.scale ((3/8:ℝ) / (count n * mesh n ^ 2)) (Lead.time.mul Lead.time)

#print axioms traced_mixed
#print axioms mixed_eval
#print axioms mixed_pos
#print axioms flat_zero
#print axioms pair_coefficient
end ADM.Split.FlatPair
