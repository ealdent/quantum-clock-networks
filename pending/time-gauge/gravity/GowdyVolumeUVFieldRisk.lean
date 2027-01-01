import GowdyVolumeUVFieldEstimate

/-! # One fixed estimator is consistent for every normalizable input -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

/-- The error set includes every inadmissible empirical value. -/
def bad (b ε : ℝ) (N : ℕ) : Finset (Fin N → Bool) := by
  classical
  exact Finset.univ.filter fun e =>
    ¬(Binary.read e ∈ Ioo (0:ℝ) 1 ∧ |estimate e - b| < ε)

def risk (b ε : ℝ) (N : ℕ) (x : State) : ℝ := (instrument b N).mass x (bad b ε N)

theorem risk_lower (b ε : ℝ) (N : ℕ) (x : State) : 0 ≤ risk b ε N x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem risk_bound (b : ℝ) {ε : ℝ} (hε : 0 < ε) (hN : 0 < N) (x : State) :
    risk b ε N x ≤ budget b N x / (gap b ε)^2 := by
  apply bad_mass _ hN _ _ (gap_pos b hε)
  intro e he
  exact le_of_not_gt fun h => (Finset.mem_filter.mp he).2 (accuracy b ε e h)

theorem Tail.risk_bound {M : ℕ} (h : Tail M x) (b : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hM : M ≤ N) (hN : 0 < N) :
    risk b ε N x ≤ (2 / (N:ℝ) + 4 * ((M:ℝ)/N)^2) * ‖x‖^2 / (gap b ε)^2 :=
  (Field.risk_bound b hε hN x).trans
    (div_le_div_of_nonneg_right (h.budget_bound b hM hN) (sq_nonneg _))

theorem risk_limit {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 b)) {X : ℕ → State}
    (hX : Tendsto X atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => risk (B N) ε N (X N)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => risk_lower _ _ _ _)
    ((eventually_gt_atTop 0).mono fun N hN => risk_bound _ hε hN _) ?_
  simpa only [Function.comp_def,zero_div] using (budget_limit B hX).div
    ((((gap_cont ε).tendsto b).comp hB).pow 2) (sq_pos_of_pos (gap_pos b hε)).ne'

theorem consistent (b : ℝ) (x : State) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => risk b ε N x) atTop (𝓝 0) :=
  risk_limit tendsto_const_nhds tendsto_const_nhds hε

#print axioms risk_lower
#print axioms risk_bound
#print axioms Tail.risk_bound
#print axioms risk_limit
#print axioms consistent

end ADM.Gowdy.VolumeUV.Field
