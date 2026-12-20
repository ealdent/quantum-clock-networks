import Formal.ClockBlindFrameSigned

/-!
Keep the two odd factors separate. One sine factor costs one port. One imaginary cross term costs two ports. The remaining polynomial uses the unsigned comparison variables.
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

def cross (p t : ℝ) := (1-2*p)*2*amplitude p*PortRead.gain t

def basis (c : ℂ) (i j : ℕ) (f : ℝ → ℝ → ℝ) (p t : ℝ) : ℂ :=
  c * ↑(oddPart p t ^ i * cross p t ^ j * f p (PortRead.gain t))

inductive Form : ℕ → (ℝ → ℝ → ℂ) → Prop
  | atom (c : ℂ) {i j m n : ℕ} {f} (w : Terms m f) (b : i+2*j+m ≤ n) :
      Form n (basis c i j f)
  | add {n : ℕ} {F G} (h : Form n F) (g : Form n G) :
      Form n (fun p t => F p t + G p t)
  | agree {n : ℕ} {F G} (h : Form n F)
      (e : ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t, F p t = G p t) : Form n G

theorem Form.raise (h : Form n F) (b : n ≤ m) : Form m F := by
  induction h with
  | atom c w g => exact .atom c w (g.trans b)
  | add _ _ x y => exact (x b).add (y b)
  | agree _ e x => exact (x b).agree e

theorem product (c z : ℂ) (i j k l : ℕ) (f g : ℝ → ℝ → ℝ) (p t : ℝ) :
    basis c i j f p t * basis z k l g p t =
      basis (c*z) (i+k) (j+l) (fun x y => f x y*g x y) p t := by
  simp only [basis,pow_add,Complex.ofReal_mul]
  ring

theorem times_atom (c : ℂ) (v : Terms a f) (b : i+2*j+a ≤ n) (z : Form m G) :
    Form (n+m) (fun p t => basis c i j f p t * G p t) := by
  induction z with
  | @atom z k l b m g w h =>
    exact (Form.atom (c*z) (i:=i+k) (j:=j+l) (v.mul w) (by omega)).agree
      (fun _ _ _ => (product ..).symm)
  | add _ _ x y =>
    simp only [mul_add]
    exact x.add y
  | agree _ e x => exact x.agree (fun p h t => by rw [e p h t])

theorem Form.mul (h : Form n F) (g : Form m G) :
    Form (n+m) (fun p t => F p t * G p t) := by
  induction h with
  | atom c w b => exact times_atom c w b g
  | add _ _ x y =>
    simp only [add_mul]
    exact x.add y
  | agree _ e x => exact x.agree (fun p h t => by rw [e p h t])

theorem constant (c : ℂ) (n : ℕ) : Form n (fun _ _ => c) :=
  (Form.atom c (i:=0) (j:=0) (LagMoment.constant 1 n) (by omega)).agree (by intros;simp [basis])

theorem Form.smul (h : Form n F) (c : ℂ) :
    Form n (fun p t => c * F p t) := by
  simpa only [zero_add] using (constant c 0).mul h

end ClockNetwork.BlindCost
