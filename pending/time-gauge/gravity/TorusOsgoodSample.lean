import TorusOsgoodJetComp
import TorusOsgoodClipLimit
import TorusClipProfiles

/-! # Retained coordinates and the common compact set of chart arguments -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
abbrev ChartState := TorusAtlas.State
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


def unitFrame (frame : ScaleTT.Frame) : ScaleTT.Frame :=
  {frame with unit := 1, positive := zero_lt_one}

def sample (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (S : Finset Site)
    (z : Mode S → ℂ) : ChartState :=
  weaken (includeFinite S (TorusAtlas.Clip.restrict a (decode (unitFrame β) ρ S (0,z))))

def placement (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (S : Finset Site) :=
  (decode (unitFrame β) ρ S).comp
    (ContinuousLinearMap.inr ℝ ℝ (Mode S → ℂ))

theorem sample_cap (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : 0 < a)
    (S : Finset Site) : ∃ M, JetCap univ (sample β ρ a S) M 1 := by
  obtain ⟨C,h⟩ := TorusAtlas.Clip.restrict_bounded ha S
  have he : JetCap univ (TorusAtlas.Clip.restrict (S:=S) a) C 1 := by
    refine ⟨(norm_nonneg _).trans (h 0).1,zero_le_one,
      fun _ _ => (TorusAtlas.Clip.restrict_smooth a S).contDiffAt,
      fun x _ => by simpa only [mul_one] using (h x).1,
      fun x _ => by simpa only [one_pow,mul_one] using (h x).2⟩
  exact ⟨_, (JetCap.clm (weaken.comp (includeFinite S))).comp
    (he.comp (JetCap.clm (placement β ρ S)))⟩

theorem unit_data (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (ha : 0 < a) (t : ℝ) (z : AllMode → ℂ) :
    data frame ρ ha frame.unit t z =
      data (unitFrame β) ρ ha 1 t (frame.unit • z) := by
  have hQ : TorusAtlas.Clip.rawQ frame ρ frame.unit z =
      TorusAtlas.Clip.rawQ (unitFrame β) ρ 1 (frame.unit • z) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · simp [TorusAtlas.Clip.rawQ]
      ring
    · simp [TorusAtlas.Clip.rawQ,TorusAtlas.Clip.sumLabel,TorusAtlas.Clip.diffLabel,unitFrame,hb]
      split <;> ring
  have hP : TorusAtlas.Clip.rawP frame ρ frame.unit z =
      TorusAtlas.Clip.rawP (unitFrame β) ρ 1 (frame.unit • z) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · simp [TorusAtlas.Clip.rawP]
      ring
    · simp [TorusAtlas.Clip.rawP,TorusAtlas.Clip.sumLabel,TorusAtlas.Clip.diffLabel,unitFrame,hb]
      split <;> ring
  rw [data,data,hQ,hP]

theorem sample_raw (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (ha : 0 < a) (S : Finset Site) (z : AllMode → ℂ) :
    weaken (cutoff S (data frame ρ ha frame.unit 0 z)) =
      sample β ρ a S (frame.unit • (z ∘ embed S)) := by
  rw [unit_data hb,TorusAtlas.cutoff_eq,ContinuousLinearMap.comp_apply]
  have e := projection (unitFrame β) ρ ha S 0 (frame.unit • z)
  exact congrArg (fun y => weaken (includeFinite S y)) e

theorem sample_base (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (ha : 0 < a) (r : ℝ) (S : Finset Site) (z : AllMode → ℂ) :
    weaken (cutoff S (data frame ρ ha frame.unit r z)) =
      ((r,0,0) : ChartState) + sample β ρ a S (frame.unit • (z ∘ embed S)) := by
  rw [← sample_raw hb ρ ha S z]
  change (r,_) = ((r,0,0) : ChartState) + (0,_)
  rw [Prod.mk_add_mk,add_zero,Prod.mk_add_mk,zero_add,zero_add]
  rfl

#print axioms sample_cap
#print axioms sample_base
end ADM.Quantum.Osgood
