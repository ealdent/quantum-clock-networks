import TorusOrbitBoundTail

/-! # An explicit scale-dependent positive energy on the weak atlas -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}

/-- Physical spatial frequency times the unsmeared Fourier reading. -/
def gradientMode (i : Index) := K i • massMode i

theorem gradientMode_norm (i : Index) : ‖gradientMode i‖ ≤ |loss i| * budget i := by
  have hk := K_ge_one i
  have he := envelope_pos i
  have ho := K_pos i
  have hl : K i * envelope i ≤ budget i := by
    have ht : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold budget
    exact mul_le_mul (by nlinarith : K i ≤ 2 * K i ^ 2)
      (Real.exp_le_exp.mpr (by linarith)) he.le (by positivity)
  have hlo := loss_pos i
  rw [abs_of_pos hlo]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hlo.le ((mul_nonneg ho.le he.le).trans hl)) ?_
  intro x
  change ‖K i * (loss i * envelope i * (x.2 i))‖ ≤ _
  rw [show K i * (loss i * envelope i * (x.2 i)) =
      loss i * (K i * envelope i) * x.2 i by ring,
    norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ loss i * (K i * envelope i))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl hlo.le)
    ((x.2.norm_coe_le_norm _).trans (norm_snd_le _)) (norm_nonneg _)
    (mul_nonneg hlo.le ((mul_nonneg ho.le he.le).trans hl))

def stiffness (x : Coord) := massForm gradientMode x x

theorem stiffness_smooth : ContDiff ℝ 2 stiffness := massForm_smooth gradientMode

theorem stiffness_value (x : Coord) :
    stiffness (weakCoord x) = ∑' i, (K i * coefficient x.2 i)^2 := by
  rw [stiffness,massForm_apply gradientMode_norm]
  simp only [gradientMode,ContinuousLinearMap.smul_apply,smul_eq_mul,massMode_eval,sq]

theorem stiffness_pos (x : Coord) : 0 ≤ stiffness (weakCoord x) := by
  rw [stiffness_value]
  exact tsum_nonneg fun _ => sq_nonneg _

theorem physicalMass_pos (x : Coord) : 0 ≤ physicalMass (weakCoord x) := by
  rw [physicalMass_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

theorem mass_frame (x : Coord) :
    physicalMass (weakCoord x) = TorusSpace.avg (pair (frame x) (frame x)) := by
  rw [physicalMass_apply,frame_pair,TorusAtlas.coordPair,LatticeAtlas.modePair]
  simp only [sq]

/-- This is the square of the physical comoving L² size of the two TT fields. -/
def comovingSq (d : ChartState) :=
  physicalMass (weakCoord d.2.1) + physicalMass (weakCoord d.2.2)

theorem comovingSq_pos (d : ChartState) : 0 ≤ comovingSq d :=
  add_nonneg (physicalMass_pos _) (physicalMass_pos _)

def inertia (r : ℝ) := 4 * exp (-4*r)

theorem inertia_pos (r : ℝ) : 0 < inertia r := by unfold inertia; positivity

/-- At scale r the spatial part is I - Δ, the momentum part 4 exp(-4r) I.
This energy is defined on weak coordinates, as required by the packet theorem. -/
def vacuumEnergy (y : ChartState) :=
  physicalMass y.2.1 + stiffness y.2.1 + inertia y.1 * physicalMass y.2.2

theorem vacuumEnergy_smooth : ContDiff ℝ 2 vacuumEnergy := by
  have h : ContDiff ℝ 2 (fun y : ChartState => inertia y.1) := by unfold inertia; fun_prop
  exact ((physicalMass_smooth.comp (contDiff_fst.comp contDiff_snd)).add
    (stiffness_smooth.comp (contDiff_fst.comp contDiff_snd))).add
    (h.mul (physicalMass_smooth.comp (contDiff_snd.comp contDiff_snd)))

theorem vacuumEnergy_eval (d : ChartState) :
    vacuumEnergy (weaken d) = physicalMass (weakCoord d.2.1) +
      stiffness (weakCoord d.2.1) + inertia d.1 * physicalMass (weakCoord d.2.2) := rfl

theorem vacuumEnergy_pos (d : ChartState) : 0 ≤ vacuumEnergy (weaken d) :=
  add_nonneg (add_nonneg (physicalMass_pos _) (stiffness_pos _))
    (mul_nonneg (inertia_pos _).le (physicalMass_pos _))

theorem vacuumEnergy_zero (r : ℝ) : vacuumEnergy (weaken (r,0,0)) = 0 := by
  simp [vacuumEnergy_eval,physicalMass_zero,stiffness]

#print axioms gradientMode_norm
#print axioms mass_frame
#print axioms vacuumEnergy_smooth
#print axioms vacuumEnergy_zero
end ADM.Quantum.Osgood
