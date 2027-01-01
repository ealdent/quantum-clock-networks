import TorusOrbitBoundAxis
import TorusRateData
import TorusMetricProjection
import TorusSmoothRaw

/-! # Compact uniform Fourier estimates for ADM Hamiltonian rates -/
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

open TorusAtlas (Gauge gauge_exists)
open TorusSpace (eval)
open TorusAtlas.Smooth (LocalBound fold_cell fundamental Control)
open TorusAtlas.Project (readout Matches)
open TorusAtlas (read)
open LatticeAtlas (loss loss_pos)
open TensorForm (K_pos K_ge_one)

private theorem partial_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : Set E} (n : ℕ)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ →L[ℝ] ℝ)
    (h : ∀ y ∈ K, AnalyticAt ℝ f y) :
    ContinuousOn (fun y => D (iteratedFDeriv ℝ n f y)) K := by
  have hf : ContinuousOn (iteratedFDeriv ℝ n f) K := by
    intro y hy
    have m : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y :=
      ((h y hy).contDiffAt (n:=ω)).differentiableAt_iteratedFDeriv (by simp)
    exact m.continuousAt.continuousWithinAt
  exact D.continuous.comp_continuousOn hf

theorem analytic_locally_bounded (w : Window u a) {A : ChartState → Tensor TorusSpace.R}
    (h : ∀ {d}, Ball s u.t d → ∀ i j x, AnalyticAt ℝ (read A i j) (d,x)) :
    LocalBound (domain s a) (A ∘ weaken) := by
  intro i j js
  let g := read A i j
  let D := fun z => TorusAtlas.Smooth.probeJet js (iteratedFDeriv ℝ js.length g z)
  have h₁ : ContinuousOn D (compactSet s a ×ˢ fundamental) := by
    apply partial_continuous (f:=g) _ (TorusAtlas.Smooth.probeJet js)
    intro y hy
    exact h (w.inside _ (TorusAtlas.Clip.compact_subset s a hy.1)) i j y.2
  obtain ⟨B,hB⟩ := ((compact s a).prod (show IsCompact fundamental from isCompact_Icc)).exists_bound_of_continuousOn h₁
  have he (d : ChartState) (hd : d ∈ domain s a) (x : Point) :
      |eval x (Contact.partials js (A (weaken d) i j))| ≤ |B| := by
    obtain ⟨y,hy,ey⟩ := fold_cell x
    have hu := (w.inside _ hd).relaxed
    rw [← ey,TorusAtlas.Smooth.jet_identity (f:=fun z => A z i j) js (h hu i j y)]
    have he' := hB (weaken d,y) ⟨mem_compactSet hd,hy⟩
    rw [Real.norm_eq_abs] at he'
    exact he'.trans (le_abs_self B)
  exact ⟨|B|,abs_nonneg _,Eventually.of_forall fun S d hd x =>
    ⟨he _ (cutoff_mem S hd) x,he _ hd x⟩⟩

#print axioms analytic_locally_bounded
end ADM.Quantum.Osgood
