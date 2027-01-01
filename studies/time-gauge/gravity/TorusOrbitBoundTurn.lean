import TorusOrbitBoundGrid

/-! # Rotation covariance, including the full Einstein symbol's derivatives -/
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

abbrev direction (j : I) := AntiWick.Infinite.component j

def rotate (R : Finset Site) (j : I) (l : ℝ) :
    (Mode R → ℂ) →L[ℝ] (Mode R → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    phase (direction j) l (embed R i) •
    (ContinuousLinearMap.proj i : (Mode R → ℂ) →L[ℝ] ℂ)

theorem rotate_apply (R : Finset Site) (j : I) (l : ℝ) (z : Mode R → ℂ) (i : Mode R) :
    rotate R j l z i = phase (direction j) l (embed R i) * z i := rfl

theorem rotate_labels (R : Finset Site) (j : I) (l : ℝ) (z : Labels) :
    rotate R j l (z ∘ embed R) = turn (direction j) l z ∘ embed R := rfl

theorem clock_axis (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) (i : Mode R) (v : ℂ) :
    quadrature 1 (clockK b ρ w t).toProbe (embed R i) v z =
      v.re * quadrature 1 (clockK b ρ w t).toProbe (embed R i) 1 z +
      v.im * quadrature 1 (clockK b ρ w t).toProbe (embed R i) Complex.I z := by
  let K := clockK b ρ w t
  rw [← interior_quadrature z 1 K i v,← interior_quadrature z 1 K i 1,
    ← interior_quadrature z 1 K i Complex.I]
  unfold quadrature
  rw [along_axis (clock_interior b ρ w R t z) i v,Complex.add_re]
  simp only [K,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem clock_axis_turn (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) (j : I) (l : ℝ) (i : Mode R) (v : ℂ) :
    quadrature 1 (clockK b ρ w t).toProbe (embed R i) v z =
      (phase (direction j) l (embed R i) * v).re *
        quadrature 1 (clockK b ρ w t).toProbe (embed R i) 1 (turn (direction j) l z) +
      (phase (direction j) l (embed R i) * v).im *
        quadrature 1 (clockK b ρ w t).toProbe (embed R i) Complex.I (turn (direction j) l z) := by
  rw [← clock_axis]
  unfold quadrature
  rw [along_turn ((clockK b ρ w t).invariant j) l]

theorem column_eval (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) (i : Mode R) :
    column β ρ w R t z i =
      (quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (embed R i) Complex.I z /
        Real.sqrt 2) • (1:ℂ) -
      (quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (embed R i) 1 z /
        Real.sqrt 2) • Complex.I := by
  rw [column,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis,Ne.symm h]
  · simp

#print axioms clock_axis_turn
end ADM.Quantum.Osgood
