import Formal.ClockLagShapeRatio

/-!
Keep two independent constraints on the comparison monomials. One counts requested ports and the other limits the largest exponent of the unknown cosine deficit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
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
variable {d : I → Fin 3} {P : ℝ[X]}
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

inductive Level : ℕ → ℕ → (ℝ → ℝ → ℝ) → Prop
  | one (c : ℝ) {a e n m : ℕ} (l : a ≤ e) (h : e ≤ 2*a) (cost : 2*a+3 ≤ n) (power : e ≤ m) :
      Level n m (LagMoment.term c a e)
  | add {n m : ℕ} {f g} (x : Level n m f) (y : Level n m g) :
      Level n m (fun p u => f p u + g p u)

def Separates (S U : Set ℝ) (f : ℝ → ℝ → ℝ) :=
  ∀ p ∈ S, ∀ u ∈ U, 0 < skew p * f p u

def Test (S U : Set ℝ) (n m : ℕ) := ∃ f, Level n m f ∧ Separates S U f

def Least (S U : Set ℝ) (n m : ℕ) :=
  Test S U n m ∧ ∀ j < m, ¬ Test S U n j

theorem Level.width (h : Level n m f) : 3 ≤ n := by
  induction h with
  | one _ _ _ b _ => omega
  | add _ _ y _ => exact y

theorem Level.agree (h : Level n m f) (w : ∀ p u, f p u = g p u) : Level n m g :=
  (show f = g from funext fun p => funext (w p)) ▸ h

theorem Level.raise (h : Level n m f) (v : n ≤ N) (w : m ≤ k) : Level N k f := by
  induction h with
  | one c l b r e => exact .one c l b (r.trans v) (e.trans w)
  | add _ _ x y => exact (x v w).add (y v w)

theorem Level.reduce (h : Level n m f) : Terms (2*m) f := by
  induction h with
  | one c l b _ e => exact .one c l b (by omega)
  | add _ _ x y => exact x.add y

theorem Level.usual (h : Level n m f) : Terms (n-3) f := by
  induction h with
  | one c l b r _ => exact .one c l b (by omega)
  | add _ _ x y => exact x.add y

theorem Level.rescale (h : Level n m f) (b : ℝ) :
    Level n m (fun p u => f p (b*u)) := by
  induction h with
  | @one c a e z m l d y t =>
    apply (Level.one (c*b^e) l d y t).agree
    intro p u
    rw [LagMoment.term,LagMoment.term,mul_pow]
    ring
  | add _ _ x y => exact x.add y

theorem Level.regular (h : Level n m f) : Continuous (fun z : ℝ × ℝ => f z.1 z.2) := by
  induction h with
  | one _ _ _ _ _ => unfold LagMoment.term PortPoly.overlap;fun_prop
  | add _ _ x y => exact x.add y

theorem level (r : Terms N f) : Level (N+3) N f := by
  induction r with
  | one c l h b => exact .one c l h (by omega) (by omega)
  | add _ _ x y => exact x.add y

theorem zero (w : 3 ≤ n) (m : ℕ) : Level n m (fun _ _ => 0) :=
  (Level.one (a:=0) (e:=0) 0 le_rfl (by omega) (by omega) (by omega)).agree
    (by intros;simp [LagMoment.term])

theorem cut (r : Terms N f) (m : ℕ) : Level (N+3) m (LagPower.part N (m+1) f) := by
  induction r with
  | @one c a e z l h b =>
    by_cases y : e ≤ m
    · apply (Level.one c l h (by omega) y).agree
      intro p u
      rw [LagPower.first (h.trans b),if_pos (by omega)]
    apply (zero (by omega) m).agree
    intro p u
    rw [LagPower.first (h.trans b),if_neg (by omega)]
  | add _ _ x y => rw [LagPower.plus];exact x.add y

end ClockNetwork.LagShape
