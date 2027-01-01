import SplitRepeatShift
import SplitNodeShiftBase
import SplitTraceWave
import SplitTaub

/-! Translation by the constant axial vector has no constant or linear flat term. -/
noncomputable section
namespace ADM.Split.TranslationCharge
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode sinMode)
open TraceWave (withMomentum)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {n : ℕ} {k : ℤ} {e : E}

/-- Agreement at each site with the original eight-step translation. -/
def Translation (n : ℕ) (e : E) : Prop :=
  ∀ (x : Raw n) (s : Cell n), Repeat.read x s e = Repeat.read x s (SplitADM.shift e0)

theorem original (n : ℕ) : Translation n (SplitADM.shift e0) := fun _ _ => rfl

theorem nodal (n : ℕ) : Translation n (NodeShift.spatial e0) := by
  intro x s
  have ev (t : Cell n) (k : I) : eval (node n t) (e0 k) = if k = 0 then 1 else 0 := by
    by_cases h : k = 0 <;> simp [e0, h]
  simp only [NodeShift.spatial, SplitADM.shift, pairE, read_total, read_add, read_mul,
    read_diff, read_coeff, ev, deriv_e0, map_zero, sub_self, mul_zero]

theorem Translation.as_mean (he : Translation n e) (x : Raw n) :
    (grid n e).eval x = mean n (fun s => Repeat.read x s (SplitADM.shift e0)) := by
  simp only [grid, Block.eval_scale, Block.eval_collect, eval_expand, mean_eq]
  exact congrArg ((count n)⁻¹ * ·) (sum_congr rfl fun s _ => he x s)

theorem nodal_eval (x : Raw n) :
    (grid n (NodeShift.spatial e0)).eval x = (grid n (SplitADM.shift e0)).eval x :=
  ((nodal n).as_mean x).trans ((original n).as_mean x).symm

private theorem site_line (v : Raw n) (t : ℝ) (s : Cell n) :
    Repeat.read (line (diagStep n) v t) s (SplitADM.shift e0) =
      t^2 * Repeat.read v s (SplitADM.shift e0) := by
  rw [read_translation, read_translation, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [axis_eval, line, diagStep, ↓reduceIte]
  ring

/-- Exact scaling on every affine line through the flat configuration. -/
theorem Translation.scaling (he : Translation n e) (v : Raw n) (t : ℝ) :
    (grid n e).eval (line (diagStep n) v t) = t^2 * (grid n e).eval v := by
  rw [he.as_mean, he.as_mean]
  change _ = t^2 • mean n _
  rw [← map_smul]
  exact congrArg (mean n) (funext fun s => site_line v t s)

theorem Translation.flat_zero (he : Translation n e) :
    (grid n e).eval (diagStep n) = 0 := by
  have eq : line (diagStep n) 0 0 = diagStep n := by funext a; simp [line]
  simpa only [eq, zero_pow (by decide : 2 ≠ 0), zero_mul] using he.scaling 0 0

theorem Translation.flat_linear (he : Translation n e) (v : Raw n) :
    (traced v (grid n e)).eval (diagStep n) = 0 := by
  have hd := at_line (diagStep n) v (grid n e) 0
  have eq : line (diagStep n) v 0 = diagStep n := by funext a; simp [line]
  rw [eq, show (fun t => (grid n e).eval (line (diagStep n) v t)) =
    fun t => t^2 * (grid n e).eval v from funext (he.scaling v)] at hd
  simpa using hd.unique (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const ((grid n e).eval v))

theorem Translation.quadratic (he : Translation n e) (v : Raw n) :
    (FlatPair.degree (diagStep n) 2 (grid n e)).eval v = (grid n e).eval v :=
  Dispersion.quadratic_of_line _ _ _ (f := fun _ => (grid n e).eval v)
    continuousAt_const (he.scaling v)

/-- Only differentiability at zero and accumulating nonzero solutions are used. -/
theorem Translation.curve_zero (he : Translation n e) {y : ℝ → Raw n} {v : Raw n}
    (hy : y 0 = diagStep n) (hd : HasDerivAt y v 0)
    (h : ∃ᶠ t in 𝓝[≠] 0, (grid n e).eval (y t) = 0) :
    (grid n e).eval v = 0 :=
  (he.quadratic v).symm.trans (Taub.curve_zero he.flat_zero he.flat_linear hy hd h)

#print axioms Translation
#print axioms original
#print axioms nodal
#print axioms Translation.as_mean
#print axioms nodal_eval
#print axioms Translation.scaling
#print axioms Translation.flat_zero
#print axioms Translation.flat_linear
#print axioms Translation.quadratic
#print axioms Translation.curve_zero

end ADM.Split.TranslationCharge
