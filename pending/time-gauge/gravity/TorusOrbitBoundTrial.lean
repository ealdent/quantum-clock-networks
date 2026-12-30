import TorusOrbitBoundSection

/-! # Genuine cylindrical tests for a smooth error on the weakened chart -/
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

theorem smooth_trial (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ht : T ≤ a) (he : ∀ y ∈ compactSet s a, ContDiffAt ℝ 2 e y) (R : Finset Site) :
    ∃ P : Trial T R, ∀ t, |t| ≤ T →
      (P.val t).value = e ∘ stage β ρ w R t ∧
      (P.rate t).value = partialTime e ∘ stage β ρ w R t := by
  obtain ⟨b,hb,K,hk,hke,hK⟩ := smooth_collar β ρ w he
  obtain ⟨M,hm⟩ := JetCap.compact hk hke
  have h : InCollar β ρ w e K b M := ⟨hb,hm,hK⟩
  obtain ⟨C,hC⟩ := sample_cap β ρ w.pos R
  have h₁ : ContinuousOn e K := fun _ hd => (hke _ hd).continuousAt.continuousWithinAt
  have h₂ := partialTime_cont hke
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn h₁
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn h₂
  let cut := time 0 b
  have hc (l : ℝ) : |cut l| ≤ b := by simpa only [cut,sub_zero] using time_mem (w.pos.trans hb) 0 l
  have hc' (l : ℝ) (hl : |l| ≤ b) : cut l = l :=
    time_eq (by simpa only [sub_zero] using hl)
  have hh (l : ℝ) (hl : |l| ≤ T) : ∀ᶠ r in 𝓝 l, |r| ≤ b :=
    ((continuous_abs.continuousAt (x:=l)).eventually (gt_mem_nhds ((hl.trans ht).trans_lt hb))).mono
      fun _ hv => le_of_lt hv
  let P := fun t => stage β ρ w R (cut t)
  have hj (t : ℝ) : JetCap univ (P t) C 1 := hC.shift _
  have cv (t : ℝ) : Continuous (P t) := (hj t).contDiff.continuous
  have hi (t : ℝ) : ∀ z, P t z ∈ K := h.image _ _ (hc t)
  let A₀ (t : ℝ) : Probe (Mode R) := ⟨e ∘ P t,(h₁.comp_continuous (cv t) (hi t)).measurable,
    A,fun z => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hA (P t z) (hi t z)⟩
  let A₁ (t : ℝ) : Probe (Mode R) := ⟨partialTime e ∘ P t,
    (h₂.comp_continuous (cv t) (hi t)).measurable,
    B,fun z => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hB (P t z) (hi t z)⟩
  refine ⟨⟨A₀,A₁,A,fun t => (A₀ t).bounded,M*C+M*C*C,fun t _ => hm.chain (hj t) (hi t),
    ?_,?_⟩,?_⟩
  · intro t hT
    have hl := (hT.trans ht).trans hb.le
    refine ⟨M,?_⟩
    filter_upwards [(hh t hT).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with l hh' ne z
    change |(l-t)⁻¹*(e (stage β ρ w R (cut l) z)-e (stage β ρ w R (cut t) z))| ≤ M
    rw [hc' l hh',hc' t hl]
    exact h.slope hl hh' ne z
  · intro t hT z
    have hl := (hT.trans ht).trans hb.le
    change HasDerivAt (fun l => e (stage β ρ w R (cut l) z))
      (partialTime e (stage β ρ w R (cut t) z)) t
    rw [hc' t hl]
    exact (h.value_diff hl z).congr_of_eventuallyEq ((hh t hT).mono
      fun r hr => by dsimp only; rw [hc' r hr])
  · intro t hT
    dsimp only [A₀,A₁,P]
    rw [hc' t ((hT.trans ht).trans hb.le)]
    exact ⟨rfl,rfl⟩

#print axioms smooth_trial
end ADM.Quantum.Osgood
