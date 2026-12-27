import Formal.ClockPortPolyParity

/-!
Two common origins already give a polynomial of degree at most the number of inputs for any joint measurement. Only the prepared state entries need the half-turn form.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortPoly
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (clock qubit binary weights vector)
open ShellSign (Allowed)
open UnitaryClock (total localLaw)
open ToneRead (spin)
open scoped Matrix ComplexConjugate Real
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ} {p q : ℝ} {J I : Type} [Fintype I]
variable {U V : ℝ → Bool → ℂ} {a b c z : ℂ}

theorem Pair.next (h : Pair n V) (u : Entry U) :
    Pair (n+1) (fun p s => U p s * V p s) := by
  obtain ⟨a,b,c,r⟩ := u
  intro z
  constructor
  · apply ((((h (z*a)).1.raise (Nat.le_succ _)).add (h (z*b)).1.front).add (h (z*c)).2).agree
    exact fun x p => (even_step x (r x p) V z).symm
  apply ((((h (z*a)).2.raise (Nat.le_succ _)).add (h (z*b)).2.front).add (h (z*c)).1.pair).agree
  exact fun x p => (odd_step x p (r x p) V z).symm

theorem product (s : Finset J) (L : J → ℝ → Bool → ℂ) (h : ∀ i, Entry (L i)) :
    Pair s.card (fun p b => ∏ i ∈ s, L i p b) := by
  induction s using Finset.induction_on with
  | empty =>
    intro z
    simp only [prod_empty]
    refine ⟨constant _ _,(constant 0 _).agree ?_⟩
    intro x _
    simp [minus]
  | @insert i s d ih =>
    simp only [prod_insert d,card_insert_of_notMem d]
    exact ih.next (h i)

theorem readout [Fintype J] (M : Operator (I → J))
    (L : I → ℝ → Bool → Mat J) (h : ∀ i x y, Entry (fun p b => L i p b x y)) :
    Degree (Fintype.card I) (fun p =>
      RayFrame.read M (fun i => L i p true) + RayFrame.read M (fun i => L i p false)) := by
  simp only [RayFrame.read,probability,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Complex.re_sum,← sum_add_distrib,RayFrame.joint]
  apply PortPoly.sum
  intro x _
  apply PortPoly.sum
  intro y _
  have g := product univ (fun i p b => L i p b (y i) (x i)) (fun i => h i (y i) (x i))
    (BinarySign.mat M x y)
  rw [card_univ] at g
  apply g.1.agree
  intro p _
  rw [plus,mul_add,Complex.add_re]
  rfl

end ClockNetwork.PortPoly
