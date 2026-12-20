import Formal.ClockBlindCostParity

/-!
Every term surviving both reversals spends at least three ports on its signed factor. The even powers left over are unsigned comparison polynomials.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}

def Reduced (n : ℕ) (f : ℝ → ℝ → ℝ) :=
  ∃ g, Terms (n-3) g ∧ ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t,
    f p t = scale t * (PortPoly.skew p * g p (PortRead.gain t))

theorem Reduced.add (u : Reduced n f) (v : Reduced n g) :
    Reduced n (fun p t => f p t + g p t) := by
  obtain ⟨a,w,j⟩ := u
  obtain ⟨b,q,r⟩ := v
  refine ⟨_,w.add q,fun p h t => ?_⟩
  simp only [j p h,r p h,mul_add]

theorem zero (n : ℕ) : Reduced n (fun _ _ => 0) :=
  ⟨_,LagMoment.constant 0 _,fun _ _ _ => by simp⟩

theorem Reduced.agree (u : Reduced n f)
    (b : ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t, f p t = g p t) : Reduced n g := by
  obtain ⟨a,w,j⟩ := u
  exact ⟨a,w,fun p h t => (b p h t).symm.trans (j p h t)⟩

theorem difference (x : ℝ) (k : ℕ) :
    x^(2*k+1) - (-x)^(2*k+1) = 2*x*(x^2)^k := by
  rw [pow_succ,pow_succ, pow_mul,pow_mul,neg_sq]
  ring

theorem both (c : ℂ) (w : Terms m f) (b : (2*i+1)+2*(2*j+1)+m ≤ n) :
    Reduced n (project (basis c (2*i+1) (2*j+1) f)) := by
  have v := (((power time_cost i).mul (power side_cost j)).mul w).smul (16*c.re)
  refine ⟨_,v.raise (by omega),fun p h t => ?_⟩
  rw [odd_odd c _ _ w,difference,difference,square_time h,square_side h]
  linear_combination (4*c.re*timeSquare p (PortRead.gain t)^i *
    sideSquare p (PortRead.gain t)^j * f p (PortRead.gain t)) * signed h t

theorem reduce_atom (c : ℂ) (w : Terms m f) (b : i+2*j+m ≤ n) :
    Reduced n (project (basis c i j f)) := by
  rcases Nat.even_or_odd i with r|⟨a,r⟩
  · apply (zero n).agree
    intro p _ t
    rw [odd_odd c i j w,r.neg_pow]
    ring
  rcases Nat.even_or_odd j with q|⟨v,q⟩
  · apply (zero n).agree
    intro p _ t
    rw [odd_odd c i j w,q.neg_pow]
    ring
  rw [r,q]
  exact both c w (by omega)

theorem reduce (x : Form n F) : Reduced n (project F) := by
  induction x with
  | atom c w b => exact reduce_atom c w b
  | add _ _ a b =>
    apply (a.add b).agree
    intro p _ t
    simp only [project,antisym,Complex.add_re]
    ring
  | agree _ e a =>
    apply a.agree
    intro p h t
    have j : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
    simp only [project,antisym,e p h,e (1-p) j]

end ClockNetwork.BlindCost
