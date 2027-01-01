import SplitLaplaceBase
import SplitDispWaveBase

/-! # The composed one-sided derivatives on the affine metric line -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 970000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

private theorem forward_read (z : Raw n) (x : Cell n) (a : I) (e : E) :
    read z x (.step (.edge a false) e) =
      (mesh n)⁻¹ * (read z (x + rot n (arm a r1 n)) e - read z x e) := rfl

private theorem backward_read (z : Raw n) (x : Cell n) (a : I) (e : E) :
    read z x (.step (.edge a true) e) =
      -((mesh n)⁻¹ * (read z (x + rot n (-arm a r1 n)) e - read z x e)) := rfl

/-- Pure second derivatives use the two neighbors at offsets one and minus one. -/
theorem read_pure (z : Raw n) (x : Cell n) (a i j : I) :
    read z x (secondEdge a a i j) =
      (read z (x + rot n (arm a r1 n)) (q i j) + read z (x + rot n (-arm a r1 n)) (q i j) -
        2 * read z x (q i j)) / (mesh n)^2 := by
  simp only [edge_same,q,symField,read_mul,read_half,read_add,forward_read,backward_read,
    rot_neg,add_neg_cancel_right,id_eq]
  ring

theorem along (u v : Cell n → ℝ) (hu : Dispersion.Axial u) :
    Dispersion.SecondAlong secondEdge u v (Dispersion.lap u) := by
  intro x t a b i j
  by_cases hab : a = b
  · subst b
    rw [read_pure,Dispersion.line_metric,Dispersion.line_metric,Dispersion.line_metric]
    by_cases ha : a = 0
    · subst a
      rw [if_pos ⟨rfl,rfl⟩,Dispersion.lap]
      ring
    rw [if_neg (fun h => ha h.1),
      hu (x + rot n (arm a r1 n)) x (by simp [rot,arm,ha]),
      hu (x + rot n (-arm a r1 n)) x (by simp [rot,arm,ha])]
    ring
  have h : ¬ (a = 0 ∧ b = 0) := fun h => hab (h.1.trans h.2.symm)
  rw [edge_mixed hab,Dispersion.secondAlong_ddq u v hu x t a b i j,if_neg h,if_neg h]

theorem quadratic (u v : Cell n → ℝ) (hu : Dispersion.Axial u) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval (Dispersion.direction u v) =
      mean n (fun x => v x ^ 2 / 2 - 2 * u x * Dispersion.lap u x -
        3 / 2 * FlatPair.difference r1 0 u x * FlatPair.difference r2 0 u x) :=
  Dispersion.quadraticWith u v hu (along u v hu)

#print axioms read_pure
#print axioms along
#print axioms quadratic
end ADM.Split.Laplace
