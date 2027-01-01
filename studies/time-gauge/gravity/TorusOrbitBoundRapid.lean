import TorusOrbitBoundDecay

/-! # Spectral decay of both real derivatives of the actual ADM Hamiltonian -/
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

def siteFreq (i : Site) := TensorForm.K (idx i 0)
def summand (i : Site) := 1 / loss (idx i 0)

theorem siteFreq_pos (i : Site) : 0 < siteFreq i := K_pos _
theorem summand_pos (i : Site) : 0 < summand i := one_div_pos.mpr (loss_pos _)

theorem summand_sum : Summable summand :=
  LatticeAtlas.reciprocal_sum.comp_injective
    (show Function.Injective (fun i => idx i 0) from fun _ _ h => congrArg site h)

def TestsWave (M : Differential) (i : Site) (L : ℝ) : Prop :=
  ∀ k, |M (0,wave i k,0)| ≤ L ∧ |M (0,0,wave i k)| ≤ L

theorem clock_rapid (w : Window u a) (n : ℕ) :
    ∃ B ≥ 0, ∀ d ∈ domain s a, ∀ i : Site,
      TestsWave (clockJet u d) i (summand i * B / siteFreq i ^ n) := by
  obtain ⟨g⟩ := gauge_exists u
  have hv := analytic_locally_bounded w (A:=g.inner) (fun hd => g.inner_analytic hd)
  have hf := analytic_locally_bounded w (A:=g.innerCanonical)
    (fun hd => g.innerCanonical_analytic hd)
  obtain ⟨V,hV,h₁⟩ := hv.decay (n+2)
  obtain ⟨F,hF,h₂⟩ := hf.decay (n+2)
  obtain ⟨R,hR⟩ := (h₁.and h₂).exists
  refine ⟨V+F,add_nonneg hV hF,fun d hd i k => ?_⟩
  have h := w.inside d hd
  have he : g.inner (weaken d) = g.speed d := rfl
  have hq : g.innerCanonical (weaken d) = g.canonicalMomentum d := by
    rw [Gauge.canonicalMomentum,← u.K_eq h]
    rfl
  have hv' : Control (n+2) V (g.speed d) := he ▸ (hR.1 d hd).2
  have hf' : Control (n+2) F (g.canonicalMomentum d) := hq ▸ (hR.2 d hd).2
  have hp := pow_pos (siteFreq_pos i) n
  have position : readout (g.speed d) (idx i k) = clockJet u d (0,0,wave i k) :=
    (g.positions h).2 _
  have momentum : readout (g.canonicalMomentum d) (idx i k) = -clockJet u d (0,wave i k,0) := by
    have e := (g.momenta h).2 (idx i k)
    rw [TorusAtlas.Atlas.force,neg_mul] at e
    exact e
  constructor
  · rw [le_div_iff₀' hp,← abs_neg (clockJet u d _),← momentum]
    exact (hf'.majorant (idx i k)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hV) (summand_pos i).le)
  · rw [le_div_iff₀' hp,← position]
    exact (hv'.majorant (idx i k)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hF) (summand_pos i).le)

#print axioms clock_rapid
end ADM.Quantum.Osgood
