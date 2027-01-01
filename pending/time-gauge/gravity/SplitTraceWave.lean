import SplitTraceWaveModes

/-! # Balancing the quadratic charge of the uniform normal -/
noncomputable section
namespace ADM.Split.TraceWave
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq Second)
open FlatPair (pol)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

open Laplace (normalEdge)

/-- Separating the trace from all five trace-free components. -/
theorem tensor_balance (w : ℝ) (P : Tensor ℝ) :
    w / 4 + energy P = 0 ↔
      2 * (diag P)^2 = 3 * w + 12 * pair (traceless P) (traceless P) := by
  rw [energy_decomposition]
  constructor <;> intro h <;> linarith only [h]

theorem trace_required {w : ℝ} {P : Tensor ℝ} (hw : 0 < w) (h : w / 4 + energy P = 0) :
    diag P ≠ 0 := by
  intro hz
  linarith only [energy_traceless_nonneg P hz,hw,h]

theorem old_positive (hk : Nonalias n k) : 0 < oldSq (mesh n) k := by
  have hs := (Dispersion.nonalias_iff n k).mp hk
  have hf : 0 < 4 - 3 * Real.cos (k * mesh n) := by
    linarith only [Real.cos_le_one (k * mesh n)]
  exact mul_pos hf (sq_pos_of_ne_zero (div_ne_zero hs (mesh_pos n).ne'))

theorem edge_positive (hk : Nonalias n k) : 0 < newSq (mesh n) k :=
  (old_positive hk).trans_le (Dispersion.oldSq_le_newSq _ _)

private theorem wave_pos {w a b : ℝ} (hw : 0 < w) (h : a ≠ 0 ∨ b ≠ 0) :
    0 < b^2 + w*a^2 := by
  rcases h with ha | hb
  · exact add_pos_of_nonneg_of_pos (sq_nonneg b) (mul_pos hw (sq_pos_of_ne_zero ha))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb) (mul_nonneg hw.le (sq_nonneg a))

theorem old_needs_trace (hk : Nonalias n k) (δ ε a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0)
    {P : Tensor ℝ} (hP : Sym P)
    (h : (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) = 0) :
    diag P ≠ 0 := by
  rw [old_tensor hk _ _ _ _ hP] at h
  exact trace_required (wave_pos (old_positive hk) hne) h

theorem edge_needs_trace (hk : Nonalias n k) (δ ε a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0)
    {P : Tensor ℝ} (hP : Sym P)
    (h : (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) = 0) :
    diag P ≠ 0 := by
  rw [edge_tensor hk _ _ _ _ hP] at h
  exact trace_required (wave_pos (edge_positive hk) hne) h

theorem old_charge (hk : Nonalias n k) (δ ε a b τ : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε) τ) = 0 ↔
      6 * τ^2 = b^2 + oldSq (mesh n) k * a^2 := by
  rw [old_phases hk]
  constructor <;> intro h <;> linarith only [h]

theorem edge_charge (hk : Nonalias n k) (δ ε a b τ : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε) τ) = 0 ↔
      6 * τ^2 = b^2 + newSq (mesh n) k * a^2 := by
  rw [edge_phases hk]
  constructor <;> intro h <;> linarith only [h]

/-- The nonnegative isotropic momentum amplitude for a prescribed squared frequency. -/
def balancingTrace (w a b : ℝ) : ℝ := Real.sqrt ((b^2 + w*a^2) / 6)

theorem balancingTrace_sq {w : ℝ} (hw : 0 ≤ w) (a b : ℝ) :
    6 * balancingTrace w a b ^ 2 = b^2 + w * a^2 := by
  rw [balancingTrace,Real.sq_sqrt (by positivity)]
  ring

/-- This is cancellation of the uniform quadratic coefficient alone. -/
theorem old_balanced (hk : Nonalias n k) (δ ε a b : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε)
        (balancingTrace (oldSq (mesh n) k) a b)) = 0 :=
  (old_charge hk δ ε a b _).mpr (balancingTrace_sq (old_positive hk).le a b)

theorem edge_balanced (hk : Nonalias n k) (δ ε a b : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε)
        (balancingTrace (newSq (mesh n) k) a b)) = 0 :=
  (edge_charge hk δ ε a b _).mpr (balancingTrace_sq (edge_positive hk).le a b)

#print axioms tensor_balance
#print axioms trace_required
#print axioms old_positive
#print axioms edge_positive
#print axioms old_needs_trace
#print axioms edge_needs_trace
#print axioms old_charge
#print axioms edge_charge
#print axioms balancingTrace
#print axioms balancingTrace_sq
#print axioms old_balanced
#print axioms edge_balanced
end ADM.Split.TraceWave
