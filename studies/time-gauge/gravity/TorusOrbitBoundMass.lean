import TorusOrbitBoundLipschitzJet

/-! # Physical position square as a smooth function on the weak chart -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N M A₀ L₀ : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (identity_on)
variable {x₀ p₀ : Coord}

open TorusAtlas.Clip (compact_subset domain_iff)
variable {r : ℝ} {z y : ChartState} {Z : ℝ → ChartState}


variable {U₀ : Coord → ℝ}

open TorusAtlas (Gauge gauge_exists read)
open TorusSpace (eval)
open TorusAtlas.Smooth (fold_cell fundamental readout_bound)
open TorusAtlas.Project (readout)
open LatticeAtlas (loss loss_pos)
open TensorForm (K_pos K_ge_one)

open LatticeAtlas (reserve budget coefficient)
open TensorForm (Index)
open TorusAtlas (weakCoord)


/-- Extract the physical coefficient after the chart's four-power weakening. -/
def massMode (i : Index) : Coord →L[ℝ] ℝ :=
  (loss i * envelope i) •
    ((BoundedContinuousFunction.evalCLM ℝ i).comp TorusAtlas.fIn)

theorem massMode_eval (i : Index) (x : Coord) :
    massMode i (weakCoord x) = coefficient x.2 i := by
  change loss i * envelope i * (x.2 i / loss i) = envelope i * x.2 i
  field_simp [(loss_pos i).ne']

theorem envelope_small (i : Index) : envelope i ≤ 1 := by
  have ht : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg ht (K_pos _).le))

theorem massMode_norm (i : Index) : ‖massMode i‖ ≤ |loss i| * budget i := by
  have hk := K_ge_one i
  have he := envelope_pos i
  have hp : 1 ≤ 2 * TensorForm.K i ^ 2 := by nlinarith
  have hl : envelope i ≤ budget i := by
    have ht : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold budget
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hp)
    exact Real.exp_le_exp.mpr (by linarith)
  have hlo := loss_pos i
  rw [abs_of_pos hlo]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hlo.le (he.le.trans hl)) ?_
  intro x
  change ‖loss i * envelope i * (x.2 i)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg hlo.le he.le)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl hlo.le)
    ((x.2.norm_coe_le_norm _).trans (norm_snd_le _)) (norm_nonneg _)
    (mul_nonneg hlo.le (he.le.trans hl))

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def massTensor (f : Index → X →L[ℝ] ℝ) (i : Index) := (f i).smulRight (f i)

theorem scalar_square {ι : Type} {b : ι → ℝ} (h : Summable b) (hb : ∀ i, 0 ≤ b i) :
    Summable (fun i => b i * b i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (hb i) (hb i))
    (fun i => mul_le_mul_of_nonneg_right (h.le_tsum i (fun j _ => hb j)) (hb i))
    (h.mul_left _)

theorem tensors_sum {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : Index → X →L[ℝ] ℝ} {g : Index → Y}
    (h : Summable (fun i => ‖f i‖ * ‖g i‖)) :
    Summable (fun i => (f i).smulRight (g i)) := by
  apply h.of_norm_bounded
  intro i
  exact (ContinuousLinearMap.norm_smulRight_apply _ _).le

theorem mass_scalar {f : Index → X →L[ℝ] ℝ}
    (hf : ∀ i, ‖f i‖ ≤ |loss i| * budget i) : Summable (fun i => ‖f i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf LatticeAtlas.reserve

theorem mass_quadratic {f : Index → X →L[ℝ] ℝ}
    (h : Summable (fun i => ‖f i‖ * ‖f i‖)) : Summable (massTensor f) :=
  tensors_sum (f:=f) (g:=f) h

theorem mass_sum {f : Index → X →L[ℝ] ℝ}
    (hf : ∀ i, ‖f i‖ ≤ |loss i| * budget i) : Summable (massTensor f) :=
  mass_quadratic (scalar_square (mass_scalar hf) (fun _ => norm_nonneg _))

def massForm (f : Index → X →L[ℝ] ℝ) := ∑' i, massTensor f i

theorem massForm_smooth (f : Index → X →L[ℝ] ℝ) :
    ContDiff ℝ 2 (fun y => massForm f y y) :=
  ((contDiff_const (c:=massForm f)).clm_apply contDiff_id).clm_apply contDiff_id

theorem massForm_apply {f : Index → X →L[ℝ] ℝ}
    (hf : ∀ i, ‖f i‖ ≤ |loss i| * budget i) (x y : X) :
    massForm f x y = ∑' i, f i x * f i y := by
  let g := (ContinuousLinearMap.apply ℝ ℝ y).comp
    (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) x)
  exact g.map_tsum (mass_sum hf)
end

def physicalMass (x : Coord) : ℝ :=
  (∑ g, x.1 g ^ 2) + massForm massMode x x

theorem physicalMass_smooth : ContDiff ℝ 2 physicalMass := by
  apply ContDiff.add
  · exact ContDiff.sum fun g _ => by fun_prop
  exact massForm_smooth massMode

theorem physicalMass_zero : physicalMass 0 = 0 := by simp [physicalMass]

theorem mass_apply (x y : Coord) :
    massForm massMode (weakCoord x) (weakCoord y) =
      ∑' i, coefficient x.2 i * coefficient y.2 i := by
  rw [massForm_apply massMode_norm]
  simp only [massMode_eval]

theorem physicalMass_apply (x : Coord) :
    physicalMass (weakCoord x) =
      (∑ g, x.1 g ^ 2) + ∑' i, coefficient x.2 i ^ 2 := by
  rw [physicalMass,mass_apply]
  simp only [sq]
  rfl

#print axioms mass_sum
#print axioms physicalMass_smooth
#print axioms physicalMass_apply
end ADM.Quantum.Osgood
