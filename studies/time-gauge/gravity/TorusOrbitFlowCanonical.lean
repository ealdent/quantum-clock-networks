import TorusOrbitFlowMotion

/-! # Einstein chart Hamilton equations for every invariant smooth cylinder -/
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

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}

open TorusAtlas (wave tone tone_apply)
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
open TorusAtlas.Clip (slots unchanged bound slots_injective encode qr)
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq)
variable {d : TorusAtlas.State}


theorem finite_axes {κ : Type} [Fintype κ] [DecidableEq κ] (z : κ → ℂ) :
    z = ∑ i : κ, ((z i).re • axis i 1 + (z i).im • axis i Complex.I) := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [axis,Complex.real_smul]
  · intro j _ h
    simp [axis,Ne.symm h]
  · simp

theorem ChartTrack.canonical_rate (q : ChartTrack T β ρ w F x p)
    (ht : |t| ≤ T) (f : (Mode R → ℂ) → ℝ) :
    cylinderRate β ρ w t (labels β ρ x p t) f =
      fderiv ℝ f (labels β ρ x p t ∘ embed R)
        (motion β ρ u (s+t,x t,p t) ∘ embed R) := by
  rw [finite_axes (motion β ρ u (s+t,x t,p t) ∘ embed R),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp only [Function.comp_apply,q.motion_re ht,q.motion_im ht]
  ring

/-- The reference is assumed continuous in each mode. The derivative is a
consequence of bounded quantum measurements, including for classical
cylinders with arbitrary growth, e.g. invariant polynomials. -/
theorem ChartTrack.canonical_equation (q : ChartTrack T β ρ w F x p)
    (e : Comparison T D C β ρ w F G)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    {f : (Mode R → ℂ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ i, Invariant (AntiWick.Infinite.component i ∘ embed R) f)
    (ht : |t| < T) :
    HasDerivAt (fun r => f (labels β ρ x p r ∘ embed R))
      (fderiv ℝ f (labels β ρ x p t ∘ embed R)
        (motion β ρ u (s+t,x t,p t) ∘ embed R)) t := by
  rw [← q.canonical_rate ht.le]
  exact q.cylinder e hv hf hi ht

#print axioms ChartTrack.canonical_equation
end ADM.Quantum.Osgood
