import SignalInfo.Extension.ShiftCut

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H} {p : Fin n → ℝ}

/-- The two log r constants cancel. Both traces are finite for each r > 0. -/
def regTrace (X Y : State b) (r : ℝ) :=
  diagTrace b (cfc (resolventLog r) X.op * X.op) -
  diagTrace b (cfc (resolventLog r) Y.op * X.op)

def corrected (X Y : State b) (r : ℝ) :=
  regTrace X Y r + diagTrace b (errorOp X.op r) - diagTrace b (errorOp Y.op r)

theorem shiftLimit (X Y : State b) {r : ℝ} (h : 0 < r) :
    Tendsto (shiftCut X Y r) atTop (𝓝 (corrected X Y r)) := by
  have a (Z : State b) := weightedLimit X.pos Z.pos X.hs Z.hs (resolventCont h) (resolventZero r)
  have e (Z : State b) := errorLimit Z.pos Z.hs Z.mass.summable h
  have t := (((((a X).sub (a Y)).add (e X)).sub (e Y)).sub (cornerMass X)).add (cornerMass Y)
  simp only [sub_add_cancel] at t
  exact t.congr' (Eventually.of_forall fun m => by rw [shiftCut,regularD,dif_pos h,shiftExpand])

variable [NeZero n]

/-- The shifted finite sections increase in dimension, are bounded above by
the unshifted value, and converge back to it at each fixed dimension. -/
theorem correctedLimit (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → State b) (i : Fin n) :
    Tendsto (corrected (R i) (averageState hp sp R)) (𝓝[>] 0)
      (𝓝 (operatorD hp (fun j => (R j).pos) i)) := by
  let X := R i
  let Y := averageState hp sp R
  have s (m : ℕ) : ∀ v, cornerOp b Y.op m *ᵥ v = 0 → cornerOp b X.op m *ᵥ v = 0 :=
    sectionKernel hp (fun j => (R j).pos) _ i
  have val (m : ℕ) : relative (cornerPSD X m) (cornerPSD Y m) =
      cutD (coordinates ∘ R) hp m i := cornerValue hp R i m
  have l := lindbladLimit hp sp R i
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m,hm⟩ := (l.eventually (lt_mem_nhds ha)).exists
    have t := shiftedTendsto (cornerPSD X m) (cornerPSD Y m) (s m)
    rw [val] at t
    filter_upwards [eventually_mem_nhdsWithin,t.eventually (lt_mem_nhds hm)] with r hr e
    exact lt_of_lt_of_le e ((shiftMono X Y hr).ge_of_tendsto (shiftLimit X Y hr) m)
  · intro a ha
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    refine lt_of_le_of_lt (le_of_tendsto' (shiftLimit X Y hr) fun m => ?_) ha
    refine (shiftedLe (cornerPSD X m) (cornerPSD Y m) (s m) hr).trans ?_
    rw [val]
    exact (cutMono hp _ i).ge_of_tendsto l m

/-- Umegaki relative entropy against the ensemble average, obtained from
the regularized trace of the logarithm difference. No finite entropy
hypothesis is imposed on the average or any of the signals. -/
theorem logTraceLimit (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → State b) (i : Fin n) :
    Tendsto (regTrace (R i) (averageState hp sp R)) (𝓝[>] 0)
      (𝓝 (operatorD hp (fun j => (R j).pos) i)) := by
  have v (Z : State b) := errorVanish Z.pos Z.mass.summable
  have t := ((correctedLimit hp sp R i).add (v (averageState hp sp R))).sub (v (R i))
  simpa only [corrected,sub_add_cancel,add_sub_cancel_right,add_zero,sub_zero] using t

end SignalRead.Extension
