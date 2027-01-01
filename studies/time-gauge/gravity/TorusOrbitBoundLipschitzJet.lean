import TorusOrbitBoundLipschitz

/-! # Uniform bounds for physical wave tests of the Hamiltonian Hessian -/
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


theorem clockJet_lipschitz (w : Window u a) :
    ∃ M ≥ 0, ∀ d ∈ domain s a, ∀ z ∈ domain s a, ∀ i : Site,
      TestsWave (clockJet u d - clockJet u z) i (M * ‖weaken d - weaken z‖) := by
  obtain ⟨g⟩ := gauge_exists u
  obtain ⟨V,hV,h₁⟩ := mode_lipschitz w (A:=g.inner) (fun hd => g.inner_analytic hd)
  obtain ⟨F,hF,h₂⟩ := mode_lipschitz w (A:=g.innerCanonical)
    (fun hd => g.innerCanonical_analytic hd)
  refine ⟨V+F,add_nonneg hV hF,fun d hd z hz i k => ?_⟩
  have hp (y) (hy : y ∈ domain s a) :
      readout (g.inner (weaken y)) (idx i k) = clockJet u y (0,0,wave i k) := by
    rw [show g.inner (weaken y) = g.speed y from rfl]
    exact (g.positions (w.inside _ hy)).2 (idx i k)
  have hq (y) (hy : y ∈ domain s a) :
      readout (g.innerCanonical (weaken y)) (idx i k) = -clockJet u y (0,wave i k,0) := by
    have hg : g.innerCanonical (weaken y) = g.canonicalMomentum y := by
      rw [Gauge.canonicalMomentum,← u.K_eq (w.inside _ hy)]
      rfl
    rw [hg]
    have e := (g.momenta (w.inside _ hy)).2 (idx i k)
    rw [TorusAtlas.Atlas.force,neg_mul] at e
    exact e
  have hx := h₂ _ (mem_compactSet hd) _ (mem_compactSet hz) (idx i k)
  have hv := h₁ _ (mem_compactSet hd) _ (mem_compactSet hz) (idx i k)
  rw [hq d hd,hq z hz,neg_sub_neg,abs_sub_comm] at hx
  rw [hp d hd,hp z hz] at hv
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hV) (norm_nonneg _)),
    hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF) (norm_nonneg _))⟩

theorem linearTerm_control (w : Window u a) :
    ∃ M ≥ 0, ∀ z ∈ domain s a, ∀ d ∈ domain s a, ∀ i : Site,
      TestsWave (linearTerm u z d) i (M * ‖weaken d - weaken z‖) := by
  obtain ⟨M,hM,hm⟩ := clockJet_lipschitz w
  refine ⟨M,hM,fun z hz d hd i k => ?_⟩
  have hD := jet_direction (u:=u) (w.inside _ hz) d
  have hc : Convex ℝ (domain s a) := convex_closedBall _ _
  have hv (v : ChartState) (h : ∀ y ∈ domain s a,
      |(clockJet u y - clockJet u z) v| ≤ M * ‖weaken y - weaken z‖) :
      |linearTerm u z d v| ≤ M * ‖weaken d - weaken z‖ := by
    have hv := hD.clm_apply (hasDerivAt_const (0:ℝ) v)
    simp only [map_zero,add_zero] at hv
    refine le_of_tendsto (HasDerivAt.tendsto_slope_zero_right (𝕜:=ℝ) hv).abs ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with t ht hb
    change 0 < t at ht
    change t < 1 at hb
    have ht' : z + t • (d-z) ∈ domain s a := by
      rw [show z + t • (d-z) = (1-t) • z + t • d by module]
      exact hc hz hd (by linarith) ht.le (by ring)
    have he := h _ ht'
    rw [map_add,add_sub_cancel_left,map_smul,map_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht] at he
    rw [zero_add,zero_smul,add_zero,← ContinuousLinearMap.sub_apply,smul_eq_mul,
      abs_mul,abs_inv,abs_of_pos ht,inv_mul_le_iff₀ ht]
    exact he.trans_eq (by ring)
  exact ⟨hv _ (fun y hy => (hm y hy z hz i k).1),hv _ (fun y hy => (hm y hy z hz i k).2)⟩

#print axioms linearTerm_control
end ADM.Quantum.Osgood
