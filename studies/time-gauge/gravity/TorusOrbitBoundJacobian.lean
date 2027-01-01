import TorusOrbitBoundPlane

/-! # The envelope cancels in the derivative of a physical amplitude -/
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

def clipLine (a : ℝ) (x : Slots) (i : Site) : Plane →L[ℝ] Coord :=
  (lineLift i).comp (fderiv ℝ (circularClip a) (x.2 i))

def clipSingle (a : ℝ) (x : Slots) (g : Fin 5) :=
  deriv (single a) (x.1 g) • shearUnit g

theorem clipped_wave_diff (ha : 0 < a) (x : Slots) (i : Site) (v : Plane) (r : ℝ) :
    TorusAtlas.Clip.bound ha (x + r • slots (lineLift i v)) =
      TorusAtlas.Clip.bound ha x +
        lineLift i (envelope (idx i 0) •
          (circularClip a (x.2 i + r • (envelope (idx i 0))⁻¹ • v) - circularClip a (x.2 i))) := by
  apply slots_injective
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [slots,bound_hom,lineLift,wave]
  change circularClip a (x.2 j + r • (slots (lineLift i v)).2 j) =
    circularClip a (x.2 j) + (slots (lineLift i _)).2 j
  by_cases h : j = i
  · subst j
    rw [lineLift_slots,lineLift_slots,if_pos rfl,if_pos rfl,inv_smul_smul₀
      (envelope_pos _).ne',add_sub_cancel]
  simp only [lineLift_slots,if_neg h,smul_zero,add_zero]

theorem clipped_wave (ha : 0 < a) (x : Slots) (i : Site) (v : Plane) :
    HasDerivAt (fun l : ℝ => TorusAtlas.Clip.bound ha (x + l • slots (lineLift i v)))
      (clipLine a x i v) 0 := by
  let r := envelope (idx i 0)
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (r⁻¹ • v)).const_add (x.2 i)
  have hf := ((circular_clip_smooth a).differentiable (by norm_num)
    (x.2 i + ((0:ℝ) • r⁻¹ • v))).hasFDerivAt
  have hd := ((hf.comp_hasDerivAt _ h).sub_const (circularClip a (x.2 i))).const_smul r
  have hl := ((lineLift i).hasFDerivAt.comp_hasDerivAt _ hd).const_add
    (TorusAtlas.Clip.bound ha x)
  simp only [one_smul,zero_smul,add_zero,map_smul,smul_inv_smul₀ (show r ≠ 0 from
    (envelope_pos _).ne')] at hl
  refine hl.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact clipped_wave_diff ha x i v t

theorem clipped_shear_diff (ha : 0 < a) (x : Slots) (g : Fin 5) (v r : ℝ) :
    TorusAtlas.Clip.bound ha (x + r • slots (v • shearUnit g)) =
      TorusAtlas.Clip.bound ha x + (single a (x.1 g+r*v) - single a (x.1 g)) • shearUnit g := by
  apply slots_injective
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : j = g
    · subst j
      simp [slots,bound_hom,shearUnit]
    simp [slots,bound_hom,shearUnit,h]
  funext k
  simp [slots,bound_wave,shearUnit,show (fun _ : Fin 2 => (0:ℝ)) = 0 from rfl]

theorem clipped_shear (ha : 0 < a) (x : Slots) (g : Fin 5) (v : ℝ) :
    HasDerivAt (fun l : ℝ => TorusAtlas.Clip.bound ha (x + l • slots (v • shearUnit g)))
      (v • clipSingle a x g) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add (x.1 g)
  have hf := ((single_clip_smooth a).differentiable (by norm_num)
    (x.1 g + 0*v)).hasDerivAt
  have he := (((hf.comp (0:ℝ) (h:=fun l => x.1 g+l*v) h).sub_const (single a (x.1 g))).smul_const
    (shearUnit g)).const_add (TorusAtlas.Clip.bound ha x)
  simp only [one_mul,zero_mul,add_zero] at he
  rw [clipSingle,smul_smul,mul_comm v]
  exact he.congr_of_eventuallyEq (Eventually.of_forall (clipped_shear_diff ha x g v))

#print axioms clipped_wave
#print axioms clipped_shear
end ADM.Quantum.Osgood
