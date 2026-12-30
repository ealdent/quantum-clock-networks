import TorusOrbitBoundAxis

/-! # Pullback of the physical Poisson tensor at every raw label -/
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
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

def planeAxis (k : Fin 2) : Plane := Pi.single k 1

def waveVector (a : ℝ) (x : Slots) (i : Site) (k : Fin 2) :=
  clipLine a x i (planeAxis k)

def dar (L M : Differential) (x p : Coord) :=
  L (0,x,0) * M (0,0,p) - L (0,0,p) * M (0,x,0)

def shearDar (a : ℝ) (x p : Slots) (L M : Differential) (g : Fin 5) :=
  dar L M (clipSingle a x g) (clipSingle a p g)

def waveDar (a : ℝ) (x p : Slots) (L M : Differential) (i : Site) :=
  ∑ k : Fin 2, dar L M (waveVector a x i k) (waveVector a p i k)

def rawDar (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (z : Labels)
    (L M : Differential) (j : AllMode) :=
  let v := rawDirection β ρ a z j 1
  let h := rawDirection β ρ a z j Complex.I
  L v / Real.sqrt 2 * (M h / Real.sqrt 2) - L h / Real.sqrt 2 * (M v / Real.sqrt 2)

theorem half_scale (x y : ℝ) :
    x / Real.sqrt 2 * (y / Real.sqrt 2) = x*y/2 := by
  rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num)]

theorem raw_shear_dar (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (z : Labels)
    (L M : Differential) (g : Fin 5) :
    rawDar β ρ a z L M (.inl g) =
      shearDar a (rawQ β ρ 1 z) (rawP β ρ 1 z) L M g := by
  let x := clipSingle a (rawQ β ρ 1 z) g
  let p := clipSingle a (rawP β ρ 1 z) g
  have hq : rawDirection β ρ a z (.inl g) 1 =
      (Real.sqrt 2/ρ.val) • ((0,x,0) : ChartState) := by
    simp [x,rawDirection,shearX,shearP]
  have hp : rawDirection β ρ a z (.inl g) Complex.I =
      (Real.sqrt 2*ρ.val) • ((0,0,p) : ChartState) := by
    simp [p,rawDirection,shearX,shearP]
  have hr := ρ.property
  have h2 : 0 < Real.sqrt 2 := by positivity
  unfold rawDar
  dsimp only
  rw [hq,hp]
  change _ = dar L M x p
  simp only [map_smul,smul_eq_mul,dar]
  field_simp

theorem real_wave_axis (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (z : Labels)
    (i : Site) (b : Bool) :
    rawDirection β ρ a z (.inr (i,b)) 1 =
      (β.width i)⁻¹ • ((0,waveVector a (rawQ β ρ 1 z) i 0,0) : ChartState)
      + (-(chirality b) * β.width i) • ((0,0,waveVector a (rawP β ρ 1 z) i 1) : ChartState) := by
  have hq : qRay β i b 1 = (β.width i)⁻¹ • planeAxis 0 := by
    funext k
    fin_cases k <;> simp [qRay,planeAxis]
  have hp : pRay β i b 1 = (-(chirality b) * β.width i) • planeAxis 1 := by
    funext k
    fin_cases k <;> simp [pRay,planeAxis]
  simp [rawDirection,hq,hp,waveVector]
  exact (neg_smul (chirality b * β.width i) (waveVector a (rawP β ρ 1 z) i 1)).symm

theorem imag_wave_axis (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (z : Labels)
    (i : Site) (b : Bool) :
    rawDirection β ρ a z (.inr (i,b)) Complex.I =
      (chirality b * (β.width i)⁻¹) • ((0,waveVector a (rawQ β ρ 1 z) i 1,0) : ChartState)
      + β.width i • ((0,0,waveVector a (rawP β ρ 1 z) i 0) : ChartState) := by
  have hq : qRay β i b Complex.I = (chirality b * (β.width i)⁻¹) • planeAxis 1 := by
    funext k
    fin_cases k <;> simp [qRay,planeAxis,div_eq_mul_inv]
  have hp : pRay β i b Complex.I = β.width i • planeAxis 0 := by
    funext k
    fin_cases k <;> simp [pRay,planeAxis]
  simp [rawDirection,hq,hp,waveVector]

#print axioms raw_shear_dar
end ADM.Quantum.Osgood
