import Formal.ClockBlindCostReduce

/-!
A conjugate pair of off-diagonal entries splits into an unsigned part of cost two and a term odd under population reflection, also of cost two.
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

def outer (s : Fin 3) : ℝ := if s=1 then 0 else 1
def orient (s : Fin 3) : ℝ := ![-1,0,1] s

theorem trig (s : Fin 3) (t : ℝ) :
    Real.cos (mid s t) = 1-outer s*PortRead.gain t ∧
    Real.sin (mid s t) = orient s*Real.sin t := by
  fin_cases s <;> simp [mid,OddProbe.slots,outer,orient,PortRead.gain]

def evenPart (d e p u : ℝ) :=
  1 + (-4*(d+e))*first p u + (4*d*e)*second p u

theorem even_cost (d e : ℝ) : Terms 2 (evenPart d e) :=
  ((LagMoment.constant 1 2).add (low.smul (-4*(d+e)))).add (high.smul (4*d*e))

theorem identity (h : p ∈ Set.Icc (0:ℝ) 1) (d e t : ℝ) :
    plane p (1-d*PortRead.gain t) * conj (plane p (1-e*PortRead.gain t)) =
      (evenPart d e p (PortRead.gain t):ℂ) + (↑(e-d:ℝ)*Complex.I) * (cross p t:ℂ) := by
  apply Complex.ext
  · simp only [BlindFrame.plane,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,evenPart,first,second,PortPoly.overlap]
    linear_combination (4*(1-d*PortRead.gain t)*(1-e*PortRead.gain t)) * PortPoly.square p h
  simp only [BlindFrame.plane,cross,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.add_im,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem product_form (s w : Fin 3) :
    Form 2 (fun p t => plane p (Real.cos (mid s t)) * conj (plane p (Real.cos (mid w t)))) := by
  let d := outer s
  let e := outer w
  have x : Form 2 (fun p t => (evenPart d e p (PortRead.gain t):ℂ)) :=
    (Form.atom 1 (i:=0) (j:=0) (even_cost d e) (by omega)).agree (by intros;simp [basis])
  have y : Form 2 (fun p t => ↑(e-d:ℝ)*Complex.I * (cross p t:ℂ)) :=
    (Form.atom (↑(e-d:ℝ)*Complex.I) (i:=0) (j:=1) (LagMoment.constant 1 0)
      (by omega)).agree (by intros;simp [basis])
  apply (x.add y).agree
  intro p h t
  rw [(trig s t).1,(trig w t).1]
  exact (identity h d e t).symm

end ClockNetwork.BlindCost
