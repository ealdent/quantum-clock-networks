import ShapeTowerNormal
import ShapePowerBase
import OrderFamilySector

/-! # The three-phase frame preserves the same polynomial sequences

These statements concern integer powers only. Passing to a quotient that
evaluates a complex exponent is a separate step. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem tower_insertions (N : R) : insertion N ∈ tower invariantRatio := by
  have h := tower_term invariantRatio 0 1 (region.constant N * (metric.v * scalar)) seed
    (fun j hj => (Nat.not_lt_zero j hj).elim)
  change (fun j => insertion N j) ∈ tower invariantRatio
  simpa only [insertion,Polynomial.eval_one,one_smul,mult_seed,Nat.sub_zero,mul_assoc]
    using h

theorem tower_family_index (Y : L) (α : ℂ) : ∀ p ∈ tower Y, Family.shift α p ∈ tower Y := by
  intro p hp
  change (fun j : ℕ => ((j:ℂ)-α) • p j) ∈ tower Y
  have e (j : ℕ) : (Polynomial.X - Polynomial.C α).eval (j:ℂ) = (j:ℂ)-α := by
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have h : (fun j : ℕ => ((j:ℂ)-α) • p j) =
      (fun j : ℕ => (Polynomial.X - Polynomial.C α).eval (j:ℂ) • p j) :=
    funext fun j => congrArg (fun b : ℂ => b • p j) (e j).symm
  rw [h]
  exact tower_polynomial (Polynomial.X - Polynomial.C α) hp

theorem tower_family_op (Y : L) (B : Theory) (N : R) :
    Family.Preserves (tower Y) (B.op N) := by
  have h : Family.Preserves (tower Y) (H B.u B.Λ N) := fun _ e => tower_H _ _ _ e
  have m (a : L) : Family.Preserves (tower Y) (mult a) := fun _ e => tower_mult _ e
  exact (((h.tilt (m metric.v) _).tilt (m Conformal.curvature) _).tilt (m square) _)

theorem tower_family_D (Y : L) (X : Vec R) : Family.Preserves (tower Y) (D X) :=
  fun _ e => tower_D X e

theorem tower_family_scalarK (Y : L) : Family.Preserves (tower Y) scalarK :=
  fun _ e => tower_scalarK e

#print axioms tower_insertions
#print axioms tower_family_index
#print axioms tower_family_op
#print axioms tower_family_D
#print axioms tower_family_scalarK

end ADM.Quantum.Response.Order
