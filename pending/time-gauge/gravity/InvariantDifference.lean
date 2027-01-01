import InvariantSpatial
import InvariantPhaseSymbol

/-! # Exact kinetic preimages of the full potential for every lapse

The two scalar phases have matching norm and radial derivative at every
frequency. Only the squared angular speed changes, by precisely n².
Subtracting the zero-frequency polynomial removes the whole common part.
-/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ InvariantPhase
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

def cosine (n : ℕ) : Interaction where
  val := Cn n
  slope := dCn n
  spatial i := (derivative (region.space.d i) n).1
  field := slope_Cn n

def sine (n : ℕ) : Interaction where
  val := Sn n
  slope := dSn n
  spatial i := (derivative (region.space.d i) n).2
  field := slope_Sn n

theorem kernel_kick (a : Interaction) (N : R) (z : Q) :
    (kernel N).A z (region.mom z (metric.v * a.val)) =
      pack (kick z N (region.read z a.val) (region.read z a.slope)) := by
  rw [InvariantPhase.kernel_weight N z a.field]
  have h : -(half R * half R) = algebraMap ℝ R (-1/4) := by
    rw [half,← map_mul,← map_neg]
    congr 1
    norm_num
  rw [kick,conformal,h,Algebra.smul_def (-1/4:ℝ),scalarSpeed,Algebra.smul_def (1/2:ℝ)]
  rfl

variable (u : Interaction) (Λ : ℝ) (N : R) (z : Q) (n : ℕ)

def pairWave := weightedWave u Λ (Cn n) + weightedWave u Λ (Sn n)

theorem pair_spatial : pairWave u Λ n ∈ spatialKernel :=
  spatialKernel.add_mem (weighted_spatial (cosine n) u Λ) (weighted_spatial (sine n) u Λ)

theorem energy_nat :
    energy u Λ N z ((n:L)^2) = (n:ℝ)^2 * region.calculus.value z (normal u Λ N).U := by
  rw [energy,value_potential,Metric.potential,Metric.H,← average_const integral]
  simp only [map_pow,map_natCast,constR]
  congr 1
  ring

theorem pair_value :
    (gravK N (pairWave u Λ n)).val z =
      ((-2 * flux u Λ N z (f^2) (2*scalar*f) -
        (energy u Λ N z (4*scalar^2) + (n:ℝ)^2 * region.calculus.value z (normal u Λ N).U):ℝ):ℂ) := by
  rw [pairWave,map_add,Submodule.coe_add,Pi.add_apply]
  change (gravK N (weightedWave u Λ (cosine n).val)).val z +
    (gravK N (weightedWave u Λ (sine n).val)).val z = _
  rw [weighted_kinetic _ _ _ _ _ (kernel_kick _ _ _),
    weighted_kinetic _ _ _ _ _ (kernel_kick _ _ _),← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  dsimp only [cosine,sine]
  rw [← energy_nat,energy_add,← slope_sq,← energy_add,
    ← InvariantPhase.norm_sq n,← InvariantPhase.dot n,← flux_add]
  ring

def defect := pairWave u Λ n - pairWave u Λ 0

theorem defect_spatial : defect u Λ n ∈ spatialKernel :=
  spatialKernel.sub_mem (pair_spatial _ _ _) (pair_spatial _ _ _)

theorem defect_kinetic :
    gravK N (defect u Λ n) = (-(n:ℂ)^2) • atom (normal u Λ N).U := by
  apply Subtype.ext
  funext x
  rw [defect,map_sub,Submodule.coe_sub,Pi.sub_apply,pair_value,pair_value]
  change _ = (-(n:ℂ)^2) * (atom (normal u Λ N).U).val x
  rw [atom_apply]
  push_cast
  ring

#print axioms kernel_kick
#print axioms pair_spatial
#print axioms pair_value
#print axioms defect_spatial
#print axioms defect_kinetic
end ADM.Quantum.Invariant
