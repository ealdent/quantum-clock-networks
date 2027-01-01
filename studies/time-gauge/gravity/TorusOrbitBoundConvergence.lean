import TorusOrbitBoundEstimates

/-! # Growth and summability hypotheses for a strong comparison -/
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

variable {L N : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

/-- The error and its first two derivatives are smooth on the compact
weakened chart. Its first variation on single *physical* harmonics may
grow with any one polynomial order. -/
structure RegularError (s a : ℝ) (e : ChartState → ℝ) : Prop where
  smooth : ∀ y ∈ compactSet s a, ContDiffAt ℝ 2 e y
  physical : ∃ (n : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ y ∈ compactSet s a, ∀ i,
    TestsWave (energyJet e y) i (M * siteFreq i ^ n)

theorem RegularError.majorant (w : Window u a) (h : RegularError s a e) :
    ∃ m : Site → ℝ, Summable m ∧ ∀ d ∈ domain s a, ∀ y ∈ compactSet s a, ∀ x p i,
      |waveDar a x p (energyJet e y) (clockJet u d) i| ≤ m i := by
  obtain ⟨n,M,_,hm⟩ := h.physical
  obtain ⟨B,_,hb⟩ := clock_rapid w n
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  refine ⟨_,summand_sum.mul_right (16*J^2*M*B),fun d hd y hy x p i => ?_⟩
  refine (waveDar_estimate (hm y hy i) (hb d hd i) (show ClipBound a J from hj) x p).trans
    (le_of_eq ?_)
  have hn := siteFreq_pos i
  field_simp

def fullDar (a : ℝ) (x p : Slots) (L M : Differential) :=
  (∑ g, shearDar a x p L M g) + ∑' i, waveDar a x p L M i

theorem RegularError.summable (w : Window u a) (h : RegularError s a e)
    (hd : d ∈ domain s a) {y : ChartState} (hy : y ∈ compactSet s a) (x p : Slots) :
    Summable (waveDar a x p (energyJet e y) (clockJet u d)) := by
  obtain ⟨m,hm,he⟩ := h.majorant w
  exact hm.of_norm_bounded (fun i => (Real.norm_eq_abs _).le.trans (he d hd y hy x p i))

theorem RegularError.value_continuous (h : RegularError s a e) :
    ContinuousOn e (compactSet s a) :=
  fun _ hy => (h.smooth _ hy).continuousAt.continuousWithinAt

theorem RegularError.jet_continuous (h : RegularError s a e) :
    ContinuousOn (energyJet e) (compactSet s a) := by
  have hf : ContinuousOn (fderiv ℝ e) (compactSet s a) :=
    fun _ hy => ((h.smooth _ hy).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  exact ((ContinuousLinearMap.compL ℝ ChartState ChartState ℝ).flip weaken).continuous.comp_continuousOn hf

theorem clockJet_cap (w : Window u a) :
    ∃ M ≥ 0, ∀ d ∈ domain s a, ‖clockJet u d‖ ≤ M := by
  have hc : ContinuousOn (energyJet u.hw) (compactSet s a) := by
    have hf : ContinuousOn (fderiv ℝ u.hw) (compactSet s a) :=
      fun _ hy => ((w.analytic _ hy).contDiffAt (n:=ω) |>.fderiv_right (m:=1)
        (by simp)).continuousAt.continuousWithinAt
    exact ((ContinuousLinearMap.compL ℝ ChartState ChartState ℝ).flip weaken).continuous.comp_continuousOn hf
  obtain ⟨M,hm⟩ := (compact s a).exists_bound_of_continuousOn (f:=energyJet u.hw) hc
  refine ⟨‖(-4/c:ℝ)‖ * |M|,by positivity,fun d hd => ?_⟩
  have he : fderiv ℝ u.H d = energyJet u.hw (weaken d) := by
    change fderiv ℝ (u.hw ∘ weaken) d = _
    rw [fderiv_comp _ (w.analytic _ (mem_compactSet hd)).differentiableAt
      weaken.differentiableAt,weaken.fderiv]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [clockJet,he,ContinuousLinearMap.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((energyJet u.hw (weaken d)).le_of_opNorm_le
      ((hm _ (mem_compactSet hd)).trans (le_abs_self _)) x) (norm_nonneg _)

#print axioms RegularError.majorant
#print axioms clockJet_cap
end ADM.Quantum.Osgood
