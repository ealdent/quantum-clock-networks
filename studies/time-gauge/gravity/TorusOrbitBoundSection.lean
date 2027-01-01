import TorusOrbitBoundAllowance

/-! # Smooth finite comparisons with pointwise time derivatives -/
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

def partialTime (e : ChartState → ℝ) (y : ChartState) := fderiv ℝ e y unitTime

theorem partialTime_cont (he : ∀ y ∈ K, ContDiffAt ℝ 2 e y) :
    ContinuousOn (partialTime e) K :=
  fun y hy => (((he y hy).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply
    continuousAt_const).continuousWithinAt

theorem partialTime_deriv {z : Mode R → ℂ} (he : ContDiffAt ℝ 2 e (stage β ρ w R t z)) :
    HasDerivAt (fun l => e (stage β ρ w R l z))
      (partialTime e (stage β ρ w R t z)) t := by
  have h : HasDerivAt (fun l => stage β ρ w R l z) unitTime t := by
    have h1 : HasDerivAt (fun l => ((s+l,0,0) : ChartState)) unitTime t :=
      ((hasDerivAt_id' _).const_add s).prodMk (hasDerivAt_const _ _)
    exact h1.add_const (sample β ρ a R z)
  exact (he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h

structure InCollar (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (e : ChartState → ℝ) (K : Set ChartState) (b M : ℝ) : Prop where
  width : a < b
  cap : JetCap K e M 1
  image : ∀ R t, |t| ≤ b → ∀ z, stage β ρ w R t z ∈ K

variable {z : Mode R → ℂ}

theorem InCollar.value_diff (h : InCollar β ρ w e K b M) (ht : |t| ≤ b) (z : Mode R → ℂ) :
    HasDerivAt (fun l => e (stage β ρ w R l z))
      (partialTime e (stage β ρ w R t z)) t := partialTime_deriv (h.cap.smooth _ (h.image R t ht z))

theorem InCollar.slope (h : InCollar β ρ w e K b M)
    (ht : |t| ≤ b) {r : ℝ} (hr : |r| ≤ b) (ne : r ≠ t) (z : Mode R → ℂ) :
    |(r-t)⁻¹ * (e (stage β ρ w R r z) - e (stage β ρ w R t z))| ≤ M := by
  let f := fun l => e (stage β ρ w R l z)
  have h₁ (l : ℝ) (hl : l ∈ Icc (-b) b) : DifferentiableAt ℝ f l :=
    (h.value_diff (abs_le.mpr hl) z).differentiableAt
  have h₂ (l : ℝ) (hl : l ∈ Icc (-b) b) : ‖deriv f l‖ ≤ M := by
    rw [show deriv f l = _ from (h.value_diff (abs_le.mpr hl) z).deriv, partialTime]
    have hh := (fderiv ℝ e _).le_of_opNorm_le (h.cap.first _
      (h.image R l (abs_le.mpr hl) z)) unitTime
    simpa only [mul_one,show ‖unitTime‖ = 1 by simp [unitTime,Prod.norm_def]] using hh
  have hv := (convex_Icc (-b) b).norm_image_sub_le_of_norm_deriv_le h₁ h₂
    (abs_le.mp ht) (abs_le.mp hr)
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne)),mul_comm _ M]
  simpa only [f,Real.norm_eq_abs] using hv

#print axioms InCollar.slope
end ADM.Quantum.Osgood
