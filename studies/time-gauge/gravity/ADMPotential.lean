import ADMInteraction
import ADMKernel

/-! # The actual integrated potential and its first variation

This identifies the functional derivative of the local multiplication
term, including the scalar interaction, with the variation in the
classical hypersurface deformation calculation.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 780000
variable (u : Interaction) (Λ : ℝ) (N : R) (z : Q)

/-- The density integrated as the zeroth order term of the constraint. -/
def potentialDensity : L := region.constant N * metric.energy u.localState.rest (minimal Λ)

def normal (u : Interaction) (Λ : ℝ) (N : R) : region.calculus.Normal :=
  region.normal (kernel N) (potentialDensity u Λ N)

theorem metric_prolongation (w : Fields J) :
    (region.prolong z w).tensor metric.q =
      jetT (g z).q (both (g z).q (both (g z).b (unpack (project region.flip w)).1)) := by
  rw [both_cancel _ _ (g z).reverse]
  funext i k
  simp only [Prolong.tensor, Region.prolong_apply, read_q, velocity_q, jetT]

theorem energy_prolongation (w : Fields J) :
    (region.prolong z w).j (metric.energy u.localState.rest (minimal Λ)) =
      (g z).energyJet (u.state z).rest (minimal Λ)
        (both (g z).b (unpack (project region.flip w)).1) 0
        (unpack (project region.flip w)).2 0 := by
  refine (region.prolong z w).energy_j metric (g z) _ _ _ _
    (both_sym _ (project_sym w)) (metric_prolongation z w) (read_b z) ?_ ?_ ?_ ?_
  · exact Prod.ext (read_v z) (velocity_v z w)
  · exact Prod.ext (read_w z) (velocity_w z w)
  · exact Prod.ext (read_scalar z) (velocity_scalar z w)
  · exact Prod.ext rfl ((u.field z w).trans (by rw [velocity_scalar]; rfl))

theorem read_potential :
    region.read z (potentialDensity u Λ N) =
      N * (g z).energy (u.state z).rest (minimal Λ) := by
  have h := energy_prolongation u Λ z 0
  rw [Metric.energy_expansion] at h
  rw [potentialDensity, map_mul, Region.read_const]
  exact congrArg (N * ·) (congrArg Prod.fst h)


theorem value_potential :
    region.calculus.value z (normal u Λ N).U =
      (g z).potential (u.state z) Λ integral N :=
  congrArg avg (read_potential u Λ N z)

theorem derivative_potential (w : Fields J) :
    pairing (region.mom z (potentialDensity u Λ N)) w =
      (g z).dPotential (u.state z) Λ integral N
        (unpack (project region.flip w)).1 (unpack (project region.flip w)).2 := by
  rw [← region.euler, Metric.dPotential_direct _ _ _ _ _ (project_sym w),
    potentialDensity, Region.velocity_mul, Region.velocity_const, zero_mul, zero_add,
    Region.read_const]
  exact congrArg (fun t => avg (N * t)) (congrArg Prod.snd (energy_prolongation u Λ z w))

theorem derivative_test (p : Symbol.Field R) (hp : Sym p.1) :
    pairing (region.mom z (potentialDensity u Λ N)) (pack p) =
      (g z).potentialForm (u.state z) Λ integral N p := by
  rw [derivative_potential, project_pack p hp, unpack_pack]
  rfl

theorem momentum_symmetric (a : L) : Sym (unpack (region.mom z a)).1 :=
  fun i k => region.mom_symm z a (some (k,i))

#print axioms metric_prolongation
#print axioms energy_prolongation
#print axioms value_potential
#print axioms derivative_potential
#print axioms derivative_test
#print axioms momentum_symmetric

end ADM.Quantum
