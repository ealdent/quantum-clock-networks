import TorusOrbitBoundTransport

/-! # Removing the test cutoff for the whole comparison, including the time derivative -/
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

/-- Weak differential along unit scale speed and the clipped Hamiltonian.
The two entries on each side see the position and momentum clip Jacobians
separately. The standing-frame widths have cancelled. -/
def flowError (u : Atlas s c) (a : ℝ) (e : ChartState → ℝ) (d : ChartState)
    (x p : Slots) :=
  partialTime e (weaken d) +
    fullDar a x p (energyJet e (weaken d)) (clockJet u d)

def sectionError (u : Atlas s c) (a : ℝ) (e : ChartState → ℝ) (R : Finset Site)
    (d : ChartState) (x p : Slots) :=
  partialTime e (weaken (cutoff R d)) +
    finiteDar a x p (energyJet e (weaken (cutoff R d))) (clockJet u d) R

theorem uniform_all {ι Y : Type} {l : Filter ι} (P : ι → Y → Prop)
    (hp : ∀ {A : Type} {m : Filter A} {f : A → ι}, Tendsto f m l →
      ∀ y : A → Y, ∀ᶠ j in m, P (f j) (y j)) :
    ∀ᶠ i in l, ∀ y, P i y := by
  have hh := hp (m := comap (Prod.fst : ι × Y → ι) l) tendsto_comap Prod.snd
  obtain ⟨B,hB,hB'⟩ := mem_comap.mp hh
  filter_upwards [hB] with i hi y
  exact hB' (show (i,y) ∈ Prod.fst ⁻¹' B from hi)

theorem uniform_concentration {A : Type} {l : Filter A}
    {f g h k : A → ℝ} (hε : 0 < ε)
    (h₁ : Tendsto (fun j => dist (f j) (g j)) l (𝓝 0))
    (h₂ : Tendsto (fun j => h j - k j) l (𝓝 0)) :
    ∀ᶠ j in l, |(f j + h j) - (g j + k j)| < ε := by
  filter_upwards [h₁.eventually (gt_mem_nhds (half_pos hε)),
    h₂.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε/2 by rw [abs_zero]; positivity))]
    with j hj₁ hj₂
  rw [Real.dist_eq] at hj₁
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hj₁ hj₂).trans_eq (add_halves ε))

theorem uniform_transport (w : Window u a) (h : RegularError s a e) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ d ∈ domain s a, ∀ x p,
      |sectionError u a e R d x p - flowError u a e d x p| < ε := by
  let Y := ↥(domain s a) × Slots × Slots
  let property := fun (R : Finset Site) (y : Y) =>
    |sectionError u a e R y.1.val y.2.1 y.2.2 -
      flowError u a e y.1.val y.2.1 y.2.2| < ε
  suffices hz : ∀ᶠ R in atTop, ∀ y, property R y by
    filter_upwards [hz] with R hR d hd x p
    exact hR (⟨d,hd⟩,x,p)
  refine uniform_all property ?_
  intro ι l Q hQ y
  let v := fun j => (y j).1.val
  have hd (j) : v j ∈ domain s a := (y j).1.property
  exact uniform_concentration hε (clipped_cut (partialTime_cont h.smooth) hQ hd)
    (dar_cut w h hQ hd (fun j => (y j).2.1) (fun j => (y j).2.2))

theorem exact_section (w : Window u a) (h : RegularError s a e) (ht : T ≤ a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (R : Finset Site) :
    ∃ P : Trial T R, ∀ t (hl : |t| ≤ T) z,
      P.sample t z = e (weaken (cutoff R (rawState β ρ w t z))) ∧
      P.total β ρ w hl z = sectionError u a e R (rawState β ρ w t z)
        (rawQ β ρ 1 z) (rawP β ρ 1 z) := by
  obtain ⟨P,hP⟩ := smooth_trial β ρ w ht h.smooth R
  refine ⟨P,fun t hl z => ?_⟩
  obtain ⟨hp,hr⟩ := hP t hl
  rw [Trial.sample,Trial.total,hp,hr,Function.comp_apply,Function.comp_apply,
    stage_apply,physical_cylinder β ρ w (hl.trans ht) h.smooth]
  exact ⟨rfl,rfl⟩

#print axioms uniform_transport
#print axioms exact_section
end ADM.Quantum.Osgood
