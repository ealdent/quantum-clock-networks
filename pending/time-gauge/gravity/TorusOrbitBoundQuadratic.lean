import TorusOrbitBoundHessian

/-! # Quadratic reference from the actual chart Hessian -/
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


/-- Regularity concerns only the weakened chart. Time is absolute here. -/
structure Center (s a : ℝ) (Z : ℝ → ChartState) : Prop where
  smooth : ∀ t, |t-s| ≤ a → ContDiffAt ℝ 2 (weaken ∘ Z) t
  same : ∀ t, |t-s| ≤ a → (Z t).1 = t
  inside : ∀ t, |t-s| ≤ a → Z t ∈ domain s a

def basePoint (Z : ℝ → ChartState) (y : ChartState) := weaken (Z y.1)

def displacement (Z : ℝ → ChartState) (y : ChartState) := y - basePoint Z y

/-- Set `r = 2H`. The first term uses the true Hamiltonian Hessian. The
second depends only on the position displacement. -/
def quadratic (u : Atlas s c) (r : ℝ) (Z : ℝ → ChartState)
    (U₀ : Coord → ℝ) (y : ChartState) : ℝ :=
  (r/2) * weakMatrix u (basePoint Z y) (displacement Z y) (displacement Z y) +
    U₀ (displacement Z y).2.1

theorem Center.test_smooth (h : Center s a Z) (w : Window u a)
    (hU : ContDiff ℝ 2 U₀) (r : ℝ) (hy : y ∈ compactSet s a) :
    ContDiffAt ℝ 2 (quadratic u r Z U₀) y := by
  have ht : |y.1-s| ≤ a := (domain_iff.mp (compact_subset s a hy)).1
  have hb : ContDiffAt ℝ 2 (basePoint Z) y :=
    (h.smooth _ ht).comp y contDiffAt_fst
  have hd : ContDiffAt ℝ 2 (displacement Z) y := contDiffAt_id.sub hb
  have hm : ContDiffAt ℝ 4 (weakClock u) (basePoint Z y) :=
    weakClock_smooth (w.inside _ (h.inside _ ht)).relaxed
  exact (contDiffAt_const.mul (quadratic_smooth hm hb hd)).add
    (hU.contDiffAt.comp y hd.snd.fst)

theorem Center.test_zero (h : Center s a Z) (hU : U₀ 0 = 0) (u : Atlas s c)
    (r : ℝ) (ht : |t-s| ≤ a) : quadratic u r Z U₀ (weaken (Z t)) = 0 := by
  have he : displacement Z (weaken (Z t)) = 0 := by
    change weaken (Z t) - weaken (Z (Z t).1) = _
    rw [h.same _ ht,sub_self]
  rw [quadratic,he,map_zero,mul_zero,zero_add]
  exact hU

theorem Center.test_value (h : Center s a Z) (w : Window u a)
    (U₀ : Coord → ℝ) (r : ℝ) (hd : d ∈ domain s a) :
    quadratic u r Z U₀ (weaken d) =
      (r/2) * linearTerm u (Z d.1) d (d - Z d.1) +
        U₀ (weaken (d - Z d.1)).2.1 := by
  have hz := w.inside _ (h.inside _ (domain_iff.mp hd).1)
  rw [linearTerm_eq_weak hz,ContinuousLinearMap.comp_apply,map_sub]
  rfl

#print axioms Center.test_smooth
#print axioms Center.test_value
end ADM.Quantum.Osgood
