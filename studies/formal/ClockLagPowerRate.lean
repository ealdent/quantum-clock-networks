import Formal.ClockLagPowerAngles

/-!
The least favorable chance at a calibrated step is at most cubic with two more powers per population change. Losing a fixed factor in the step calibration can cost four powers per change.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial

theorem at_bad (r : Terms N f) (y : Bounded f) (h : p ∈ Set.Icc (0:ℝ) 1)
    (s : Short t) (w : skew p * part N k f p (PortRead.gain t) ≤ 0) :
    curve f p t ≤ budget N * t^(2*k+3) := by
  have v := (le_abs_self _).trans (tail r y h (cosine s).1 k)
  have z : skew p * f p (PortRead.gain t) ≤ budget N * PortRead.gain t^k := by
    linarith only [v,w]
  calc
    _ ≤ BlindCost.scale t * (budget N * PortRead.gain t^k) :=
      mul_le_mul_of_nonneg_left z (BlindCost.scale_pos s.openStep).le
    _ = budget N * (BlindCost.scale t * PortRead.gain t^k) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (attenuation s k).2 (positive N).le

theorem known (d : Ordered (x::l)) (h : G.cap n) (s : Short t) :
    ∃ p ∈ x::l, ∃ W, Allowed (total clock) W ∧
      score G p t 0 W ≤ 1/2 + budget (n-3) * t^(2*changes x l+3) := by
  obtain ⟨f,r,y,v⟩ := envelope h
  obtain ⟨p,c,u⟩ := fixed_point d r (PortRead.gain t)
  have a := PortCut.inside (d.1 _ c)
  obtain ⟨W,w,b⟩ := v p a t
  refine ⟨p,c,W,w,?_⟩
  have g := b.trans (at_bad r y a s u)
  have i := mul_nonneg (positive (n-3)).le (pow_nonneg s.1.le (2*changes x l+3))
  linarith only [g,i]

def fraction (A : Scheme S N) := A.ratio^(2*N)/8

theorem fraction_range (A : Scheme S N) : fraction A ∈ Set.Ioo (0:ℝ) 1 := by
  unfold fraction
  exact ⟨div_pos (pow_pos A.positive _) (by norm_num),
    by linarith [pow_le_one₀ (n:=2*N) A.positive.le A.small.le]⟩

theorem window (A : Scheme S N) (s : Short t) (j : LagMoment.Keys N) :
    LagMoment.gap A (PortRead.gain t) j ∈ Set.Icc (fraction A * t) t := by
  obtain ⟨c,v⟩ := LagMoment.at_step A s.openStep (PortRead.gains s.openStep).1 le_rfl j
  have a := (cosine s).2.1
  have b := (cosine (t:=LagMoment.gap A (PortRead.gain t) j) ⟨c.1,c.2.trans s.2⟩).2.2
  rw [v] at b
  have y := pow_le_pow_of_le_one A.positive.le A.small.le
    (show 2*(N-j.val) ≤ 2*N by omega)
  have q := (mul_le_mul a y (pow_nonneg A.positive.le _) (PortRead.gains s.openStep).1.le)
    |>.trans b
  obtain ⟨e,f⟩ := fraction_range A
  refine ⟨(sq_le_sq₀ (mul_pos e s.1).le c.1.le).mp ?_,c.2⟩
  calc
    _ = fraction A ^2 * t^2 := mul_pow _ _ _
    _ ≤ fraction A * t^2 := mul_le_mul_of_nonneg_right
      (by nlinarith : fraction A ^ 2 ≤ fraction A) (sq_nonneg t)
    _ = t^2/8 * A.ratio^(2*N) := by rw [fraction];ring
    _ ≤ _ := q

theorem unknown (A : Scheme (candidates (x::l)) (4*changes x l-2)) (d : Ordered (x::l))
    (h : G.cap n) (s : Short t) :
    ∃ p ∈ x::l, ∃ z ∈ Set.Icc (fraction A * t) t, ∃ W, Allowed (total clock) W ∧
      score G p z 0 W ≤ 1/2 + budget (n-3) * t^(4*changes x l+3) := by
  obtain ⟨f,r,y,v⟩ := envelope h
  obtain ⟨p,c,j,u⟩ := some_node A d r (PortRead.gain t)
  have a := PortCut.inside (d.1 _ c)
  let z := LagMoment.gap A (PortRead.gain t) j
  obtain ⟨b,k⟩ := LagMoment.at_step A s.openStep (PortRead.gains s.openStep).1 le_rfl j
  have w : Short z := ⟨b.1,b.2.trans s.2⟩
  obtain ⟨W,g,i⟩ := v p a z
  refine ⟨p,c,z,window A s j,W,g,?_⟩
  rw [← k] at u
  have e := i.trans (at_bad r y a w u)
  rw [show 2*(2*changes x l)+3 = 4*changes x l+3 by omega] at e
  have pos := (positive (n-3)).le
  have m := e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.1.le b.2 _) pos)
  have j := mul_nonneg pos (pow_nonneg s.1.le (4*changes x l+3))
  linarith only [m,j]

end ClockNetwork.LagPower
