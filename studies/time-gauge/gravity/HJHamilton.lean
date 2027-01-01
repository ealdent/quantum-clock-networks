import HJFlowGraph

/-! # Hamiltonian derivatives on the space of fields

The scalar derivative tests hold at arbitrary configurations and
momenta. Spatially varying lapses are allowed.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000
set_option maxRecDepth 3800

variable (Λ : ℝ) (N : R) (z : Q) (p w : Fields J)

theorem fixed_momentum :
    HasDerivAt (fun t => energy Λ N (line z w t) p) (-force Λ N z p w) 0 := by
  let P : J → L := fun i => region.constant (p i)
  have e (y : Q) : region.atPoint y P = p := rfl
  have h : region.fieldD z P w = 0 := by
    funext i
    exact region.velocity_const z w (p i)
  have d := region.field_pair_deriv z P ((kernel N).act P) w
  simp only [(kernel N).read, (kernel N).diff, h, e, map_zero, LinearMap.zero_apply,
    zero_add, add_zero] at d
  rw [force, neg_neg]
  have eK : HasDerivAt (fun t => region.calculus.pair p
      ((generator Λ N).A (line z w t) p))
      ((generator Λ N).dA z w p p) 0 := by
    exact d
  have eU := region.calculus.dval z w (normal (Interaction.const 0) Λ N).U
  exact eK.add eU

theorem fixed_configuration :
    HasDerivAt (fun t : ℝ => energy Λ N z (p + t • w))
      (region.calculus.pair w (velocity Λ N z p)) 0 := by
  let A := (generator Λ N).A z
  let g := region.calculus.pair
  have e : (fun t : ℝ => energy Λ N z (p + t • w)) =
      (fun t : ℝ => energy Λ N z p + t * g w (velocity Λ N z p) + t^2 * g w (A w)) := by
    funext t
    have sym : g p (A w) = g w (A p) := ((generator Λ N).sym z).symm _ _
    change g (p + t • w) (A (p + t • w)) + _ =
      g p (A p) + region.calculus.value z (generator Λ N).U +
      t * g w ((2:ℝ) • A p) + t^2 * g w (A w)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, sym]
    ring
  rw [e]
  have d := (((hasDerivAt_id' (0:ℝ)).mul_const (g w (velocity Λ N z p))).const_add
    (energy Λ N z p)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (g w (A w)))
  norm_num at d
  exact d

#print axioms fixed_momentum
#print axioms fixed_configuration
end ADM.Quantum.HJ.Flow
