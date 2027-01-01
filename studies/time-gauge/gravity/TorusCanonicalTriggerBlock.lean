import TorusCanonicalTriggerRun
/-! # The changed outgoing state after a display-triggered intervention -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

def atPort (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) (l : ℝ) (k : ℕ) (g : ℕ → Reading a)
    (finish : ℕ → Reading a) (x : Fock.Space) (o : Report R h k) :=
  amplitude R h r k g o.1 • Successive.seat R h β (finish (mark o.1))
    (Successive.act q d y s c (g (mark o.1)) l o.2 x)

private theorem port_close (H : Near R n q d y C h) (hm : Pair.Matched s β)
    (hx : x ∈ Y) (r : Reading a) (hl : |l| ≤ C) :
    ∑ i, ‖fork (Successive.rotor P n q d y h l) i (Successive.seat R h β r x) -
      Successive.seat R h β r (Successive.act q d y s c r l i x)‖^2 ≤ R.loss h^2 := by
  have hp := displacement_pos (R.steps h)
  have hu : ‖Successive.rotor P n q d y h l (Successive.seat R h β r x) -
      Successive.seat R h β r (pairKick q d y l (epoch s c r) x)‖ ≤ R.loss h := by
    refine (H.2 β hm x hx r l hl).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  simp only [Successive.act,fork_transfer,Fin.sum_univ_two]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg (R.loss h)]

def budget (R : Protocol P L Y) (h : ℝ) (k : ℕ) := ((k:ℝ)+1)*R.loss h

theorem budget_nonneg (R : Protocol P L Y) (h : ℝ) (k : ℕ) : 0 ≤ budget R h k :=
  mul_nonneg (by positivity) (loss_nonneg ..)

theorem block_close (H : Near R n q d y C h) (hm : Pair.Matched s β)
    (hx : x ∈ Y) (r : Reading a) (hl : |l| ≤ C) (k : ℕ) (g : ℕ → Reading a)
    (finish : ℕ → Reading a) :
    ∑ o, ‖block R n q d y h β r l k g finish o (Successive.seat R h β (g 0) x) -
      atPort R q d y h β r l k g finish x o‖^2 ≤ budget R h k ^ 2 := by
  let B := fork (Successive.rotor P n q d y h l)
  let V (z : Logs R h k) := Successive.move ρ w h β (g (mark z)) (finish (mark z))
  let mid (o : Report R h k) := V o.1 (B o.2 (model R h β r k g x o.1))
  have h₁ : ∑ o, ‖block R n q d y h β r l k g finish o (Successive.seat R h β (g 0) x) -
      mid o‖^2 ≤ ((k:ℝ) * R.loss h)^2 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (monitor_close H hm hx r k g)
    simp only [block,mid,V,B,ContinuousLinearMap.mul_apply,← map_sub,move_norm]
    exact ((fork_complete (rotor_unitary P n q d y h l)).iso _).le
  have h₂ : ∑ o, ‖mid o - atPort R q d y h β r l k g finish x o‖^2 ≤ R.loss h^2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ z, mass R h r k g z * R.loss h^2 := by
        apply Finset.sum_le_sum
        intro z _
        have hpost (i : Fin 2) :
            Successive.seat R h β (finish (mark z)) (Successive.act q d y s c (g (mark z)) l i x) =
            V z (Successive.seat R h β (g (mark z))
              (Successive.act q d y s c (g (mark z)) l i x)) :=
          (move_seat ..).symm
        simp only [mid,model,atPort,hpost,map_smul,← smul_sub,← map_sub,norm_smul,
          V,move_norm,mul_pow,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (port_close H hm hx (g (mark z)) hl) (mass_pos ..)
      _ = _ := by rw [← Finset.sum_mul,mass_one,one_mul]
  have h0 := loss_nonneg R h
  exact (triangle (by positivity) h0 h₁ h₂).trans_eq (by unfold budget;ring)

#print axioms budget_nonneg
#print axioms block_close

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
