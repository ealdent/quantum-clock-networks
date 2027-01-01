import TorusOrbitBoundModalSum

/-! # Physical graph estimates that suffice for the point inequality -/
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

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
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


def plainDar (L M : Differential) :=
  (∑ g, dar L M (shearUnit g) (shearUnit g)) +
  ∑' i, ∑ k : Fin 2, dar L M (wave i k) (wave i k)

theorem fullDar_origin (ha : 0 < a) (L M : Differential) :
    fullDar a 0 0 L M = plainDar L M := by
  simp only [fullDar,plainDar,waveDar,shearDar,waveVector_zero ha,clipSingle_zero ha]

/-- The metric-dependent Hamiltonian Hessian, applied to a difference in
physical chart inputs at common scale. -/
def linearTerm (u : Atlas s c) (z d : ChartState) : Differential :=
  fderiv ℝ (clockJet u) z (d - z)

/-- Three classical estimates on a common time slice. The first concerns
the rate with the center moving and the displacement fixed. The next two
involve the ordinary, unclipped chart jets at the data and center. -/
structure GraphAt (a r B : ℝ) (u : Atlas s c) (e : ChartState → ℝ)
    (z d : ChartState) : Prop where
  moving : |partialTime e (weaken d) +
    plainDar (energyJet e (weaken d)) (clockJet u z)| ≤ B
  position : ∀ b,
    momBand (energyJet e (weaken d) - r • linearTerm u z d) b = 0
  sum : ∀ R, bandTotal R (graphCost a r d z (energyJet e (weaken d))
    (clockJet u d) (clockJet u z) (linearTerm u z d)) ≤ B

/-- Sufficient input on the physical box. No Jacobian of a clip or angular
minimization occurs in these hypotheses. For comparison energy
`H ⟨A e,e⟩ + ‖e_q‖²`, take `r = 2 H`. -/
def GraphBound (T D C r : ℝ) (_w : Window u a) (e : ChartState → ℝ)
    (x p : ℝ → Coord) : Prop :=
  ∀ t, |t| ≤ T → ∀ q m : Coord, (s+t,q,m) ∈ domain s a →
    GraphAt a r (C * phi D (e (weaken (s+t,q,m)))) u e
      (s+t,x t,p t) (s+t,q,m)

theorem GraphAt.transport (w : Window u a) (h : RegularError s a e)
    (ht : |t| ≤ a) (hx : ‖x₀‖ ≤ a/4) (hp : ‖p₀‖ ≤ a/4) (hj : ClipBound a J)
    {r : ℝ} (hg : GraphAt a r B u e (s+t,x₀,p₀) (world s t w.pos x p)) :
    |flowError u a e (world s t w.pos x p) x p| ≤ (1 + J^2) * B := by
  have hd : world s t w.pos x p ∈ domain s a := TorusAtlas.Clip.domain_bound w.pos
    (show |s+t-s| ≤ a from by simpa only [add_sub_cancel_left] using ht) _ _
  have hv : (s+t,x₀,p₀) ∈ domain s a := by
    simpa only [TorusAtlas.Clip.small_identity w.pos hx,TorusAtlas.Clip.small_identity w.pos hp] using
      TorusAtlas.Clip.domain_bound w.pos
        (show |s+t-s| ≤ a from by simpa only [add_sub_cancel_left] using ht)
        (slots x₀) (slots p₀)
  have h₁ := hj.infinite w.pos hx hp s t x p hg.position
    (h.summable w hd (mem_compactSet hd) x p)
    (h.summable w hv (mem_compactSet hd) 0 0) hg.sum
  rw [fullDar_origin w.pos] at h₁
  have hs {v y z : ℝ} (h₁ : |y-z| ≤ J^2*B) (h₂ : |v+z| ≤ B) :
      |v+y| ≤ (1+J^2)*B := by
    rw [show v+y = (v+z)+(y-z) by ring,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add h₂ h₁)
  exact hs h₁ hg.moving

variable {q m : ℝ → Coord} {r : ℝ}

theorem GraphBound.nine (hg : GraphBound T D C r w e q m)
    (hq : StrongPath T w e q m) (h : RegularError s a e) (hj : ClipBound a J) :
    BoundNine T D ((1 + J^2)*C) w e := by
  intro t ht x p
  have ht' := ht.trans hq.interval
  have hd : world s t w.pos x p ∈ domain s a := TorusAtlas.Clip.domain_bound w.pos
    (show |s+t-s| ≤ a from by simpa only [add_sub_cancel_left] using ht') _ _
  rw [mul_assoc]
  exact GraphAt.transport w h ht' (hq.smallQ t ht) (hq.smallP t ht) hj (hg t ht _ _ hd)

#print axioms GraphAt.transport
#print axioms GraphBound.nine
end ADM.Quantum.Osgood
