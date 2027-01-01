import SplitTraceWaveGrid

/-! # Uniform normal coefficients on two arbitrary phases with a constant momentum tensor -/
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

theorem old_profile (u v : Cell n → ℝ) (hu : Dispersion.Axial u) (τ : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval (direction u v τ) =
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval (Dispersion.direction u v) -
      3 * τ^2 / 2 :=
  trace_change u v hu τ metric_ddq (Dispersion.secondAlong_ddq u v hu)

theorem edge_profile (u v : Cell n → ℝ) (hu : Dispersion.Axial u) (τ : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval (direction u v τ) =
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval (Dispersion.direction u v) -
      3 * τ^2 / 2 :=
  trace_change u v hu τ metric_edge (Laplace.along u v hu)

private theorem mean_mode (hk : Nonalias n k) (ε b : ℝ) :
    mean n (b • cosMode n k ε) = 0 := by
  have he : ¬ (((n+1:ℕ):ℤ) ∣ k) := fun hd => hk (dvd_mul_of_dvd_right hd 2)
  rw [map_smul,Dispersion.mean_cosMode_zero he,smul_zero]

theorem old_tensor (hk : Nonalias n k) (δ ε a b : ℝ) {P : Tensor ℝ} (hP : Sym P) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) =
      (b^2 + oldSq (mesh n) k * a^2) / 4 + energy P := by
  have hu := (Dispersion.cosMode_axial n k δ).smul a
  rw [←Dispersion.normalWith_ddq,
    quadratic_change _ _ hu hP metric_ddq (Dispersion.secondAlong_ddq _ _ hu),
    mean_mode hk,mul_zero,add_zero,Dispersion.normalWith_ddq,Dispersion.old_phases hk]

theorem edge_tensor (hk : Nonalias n k) (δ ε a b : ℝ) {P : Tensor ℝ} (hP : Sym P) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) =
      (b^2 + newSq (mesh n) k * a^2) / 4 + energy P := by
  have hu := (Dispersion.cosMode_axial n k δ).smul a
  rw [Laplace.edge_one,quadratic_change _ _ hu hP metric_edge (Laplace.along _ _ hu),
    mean_mode hk,mul_zero,add_zero,←Laplace.edge_one,Laplace.edge_phases hk]

theorem old_phases (hk : Nonalias n k) (δ ε a b τ : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε) τ) =
      (b^2 + oldSq (mesh n) k * a^2) / 4 - 3 * τ^2 / 2 := by
  rw [direction,old_tensor hk _ _ _ _ (trace_sym τ),energy_trace,sub_eq_add_neg]

theorem edge_phases (hk : Nonalias n k) (δ ε a b τ : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε) τ) =
      (b^2 + newSq (mesh n) k * a^2) / 4 - 3 * τ^2 / 2 := by
  rw [direction,edge_tensor hk _ _ _ _ (trace_sym τ),energy_trace,sub_eq_add_neg]

#print axioms old_profile
#print axioms edge_profile
#print axioms old_tensor
#print axioms edge_tensor
#print axioms old_phases
#print axioms edge_phases
end ADM.Split.TraceWave
