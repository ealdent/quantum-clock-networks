import TorusOrbitBoundRemoval

/-! # From one classical estimate to the clipped quantum comparison -/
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


def world (s t : ℝ) (ha : 0 < a) (x p : Slots) : ChartState :=
  (s+t,TorusAtlas.Clip.bound ha x,TorusAtlas.Clip.bound ha p)

def costAt (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (e : ChartState → ℝ) (t : ℝ) (z : Labels) :=
  e (weaken (rawState β ρ w t z))

/-- The point inequality (9), before orbit minimization. The actual Hamiltonian
and the Jacobians of both clips occur in `flowError`. No cylindrical approximants
or dependence on the widths of the quantum packets occur in this hypothesis. -/
def BoundNine (T D C : ℝ) (w : Window u a) (e : ChartState → ℝ) : Prop :=
  ∀ t, |t| ≤ T → ∀ x p : Slots,
    |flowError u a e (world s t w.pos x p) x p| ≤
      C * phi D (e (weaken (world s t w.pos x p)))

theorem RegularError.trials (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h : RegularError s a e) (ht : T ≤ a)
    (hd : 0 < D) (hc : 0 ≤ C)
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ costAt β ρ w e t z)
    (h9 : BoundNine T D C w e) : PointTests T D C β ρ w (costAt β ρ w e) := by
  intro ε hε
  obtain ⟨R,hR,hQ⟩ := ((uniform_transport w h hε).and
    (uniform_sections h.value_continuous ε hε)).exists
  obtain ⟨P,hP⟩ := exact_section w h ht β ρ R
  refine ⟨R,P,Approximates.of_point hd hc ?_ hn ?_⟩
  · intro t hl z
    rw [(hP t hl z).1,costAt,abs_sub_comm,← Real.dist_eq]
    exact (hQ _ (raw_inside w (hl.trans ht) z)).le
  · intro t hl z
    rw [(hP t hl z).2]
    have h₁ := hR (rawState β ρ w t z) (raw_inside w (hl.trans ht) z)
      (rawQ β ρ 1 z) (rawP β ρ 1 z)
    have h₂ := h9 t hl (rawQ β ρ 1 z) (rawP β ρ 1 z)
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h₁.le)).trans
      (by rw [add_comm]; exact add_le_add_right h₂ ε)

theorem RegularError.angular (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h : RegularError s a e) (ht : T ≤ a) :
    Angular T (costAt β ρ w e) :=
  angular_read β ρ w ht (e := fun y => e y.2)
    (h.value_continuous.comp continuous_snd.continuousOn (fun _ hy => hy.2))

#print axioms RegularError.trials
#print axioms RegularError.angular
end ADM.Quantum.Osgood
