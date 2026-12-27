import Formal.ClockOrderModel

/-! Sensitivity of the order experiment and a separate random tick challenge. -/
noncomputable section
namespace ClockNetwork.OrderPower
open OrderBound OrderEcho OrderLink OrderModel Real

/-- Fixed 45 degree measurements fail to exclude a definite order up to
this visibility, even with exact data. -/
theorem fixed_axes {v : ℝ} (hv : 0 ≤ v) :
    DefiniteOrder (game v (1 / √2) (1 / √2)) ↔ v ≤ √2 - 1 := by
  have hp : 0 < √2 := by positivity
  rw [threshold (by positivity) (by positivity), ← mul_div_assoc, ← add_div,
    div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- A bound within Charlie's specified real, symmetric family of axes. -/
theorem ceiling (v r s : ℝ) (unit : r^2+s^2=1) :
    OrderBound.score (game v r s) ≤ 3/2 + √(1+v^2)/4 := by
  rw [score_eq, prediction]
  have bound : r+v*s ≤ √(1+v^2) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (s-v*r), congrArg (fun a => a*(1+v^2)) unit]
  linarith

/-- Every positive visibility has a test. The axes must be chosen before
the confirmatory sample, e.g. from an independent calibration. -/
theorem tuned {v : ℝ} (hv : 0 < v) :
    let a := √(1+v^2)
    let r := 1/a
    let s := v/a
    r^2+s^2 = 1 ∧ OrderBound.score (game v r s) = 3/2+a/4 ∧
      ¬ DefiniteOrder (game v r s) := by
  have hp : 0 < √(1+v^2) := by positivity
  have h := sq_sqrt (show 0 ≤ 1+v^2 by positivity)
  have good : 1 < √(1+v^2) := by nlinarith [sq_pos_of_pos hv]
  have val : 1 / √(1+v^2) + v * (v / √(1+v^2)) = √(1+v^2) := by
    rw [← mul_div_assoc, ← add_div, div_eq_iff hp.ne']
    nlinarith
  dsimp only
  refine ⟨?_, ?_, no_order (val.symm ▸ good : 1 < 1 / √(1+v^2) + v * (v / √(1+v^2)))⟩
  · rw [div_pow, div_pow, ← add_div, one_pow, h, div_self (by positivity)]
  · rw [score_eq, prediction, val]

theorem complete_cut (r s : ℝ) (hr : 0 ≤ r) (unit : r^2+s^2=1) :
    DefiniteOrder (game 0 r s) := by
  rw [threshold hr (by simp)]
  nlinarith [sq_nonneg s]

/-- With a real, common baseline visibility u, an independent partial
pinching of probability p multiplies visibility by 1-p. G and the Z
correlation agree across the two arms. -/
theorem echo_loss (u p r s : ℝ) :
    OrderBound.score (game u r s) - OrderBound.score (game (u*(1-p)) r s) = u*s*p/4 := by
  rw [score_eq, score_eq, prediction, prediction]
  ring

/-- Suppose the baseline and data constrain the predicted loss to within
ε. The two *endpoint* hypotheses have disjoint allowed loss intervals
exactly if the full expected loss exceeds twice that error budget. -/
theorem separable (loss ε : ℝ) (h : 0 ≤ loss) :
    (¬ ∃ d : ℝ, |d| ≤ ε ∧ |d-loss| ≤ ε) ↔ 2*ε < loss := by
  simp only [abs_le]
  constructor
  · intro no
    by_contra! e
    exact no ⟨loss/2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro hi ⟨d,⟨_,a⟩,b,_⟩
    linarith

/-- On the separate keep trials, k decides whether X is applied between
visits. Bob measures Z, so b is the route. -/
def witness (k b : Bool) : Bool :=
  let t := if k then arrival b else (false,false,false)
  (write .keep t).2.2

theorem tick_response (k b : Bool) : witness k b = (k && b) := by
  cases k <;> cases b <;> rfl

/-- P k b w = P(b,w | k). No conditioning on a favorable value of b. -/
abbrev Audit := Bool → Bool → Bool → ℝ

def accuracy (P : Audit) : ℝ :=
  (P false false false + P false true false + P true false false + P true true true)/2

def readout (f : Bool → Bool → Bool) : Audit :=
  fun k b w => if w = f k b then 1/2 else 0

theorem challenge :
    accuracy (readout witness) = 1 ∧
    accuracy (readout (fun _ b => b)) = 3/4 ∧
    readout witness true = readout (fun _ b => b) true := by
  refine ⟨?_,?_,?_⟩
  · norm_num [accuracy, readout, tick_response]
  · norm_num [accuracy, readout]
  · funext b w
    simp [readout, tick_response]

/-- Even allowing dependence on k, only motion of one joint cell can raise
the ceiling if Bob is fair. For a jointly prewritten pair δ = 0. -/
theorem challenge_bound (P : Audit) (δ : ℝ)
    (positive : ∀ k b w, 0 ≤ P k b w)
    (fair : ∀ k b, P k b false + P k b true = 1/2)
    (limit : P false true false - P true true false ≤ δ) :
    accuracy P ≤ 3/4 + δ/2 := by
  unfold accuracy
  linarith only [positive false false true, positive true false true, fair false false,
    fair true false, fair true true, limit]

end ClockNetwork.OrderPower
