import Formal.ClockLagMomentScheme

/-!
Products of the two observables r u and r u² span a cone of monomials. The index n charges two ports per factor. Here r is p(1-p) and u is 1-cos t.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagMoment
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
open scoped Real Matrix
variable {N i j e a b k m n : ℕ} {h u δ p t x : ℝ} {S : Set ℝ}
open PortPoly (Witness)
open PortCut (Ordered changes candidates)
variable {f g : ℝ → ℝ → ℝ}

def term (c : ℝ) (a e : ℕ) (p u : ℝ) := c * PortPoly.overlap p ^ a * u^e

inductive Terms : ℕ → (ℝ → ℝ → ℝ) → Prop
  | one (c : ℝ) {a e n : ℕ} (L : a ≤ e) (H : e ≤ 2*a) (cost : 2*a ≤ n) :
    Terms n (term c a e)
  | add {n : ℕ} {f g} (x : Terms n f) (y : Terms n g) :
    Terms n (fun p u => f p u + g p u)

theorem Terms.raise (x : Terms n f) (k : n ≤ m) : Terms m f := by
  induction x with
  | one c l h b => exact one c l h (b.trans k)
  | add _ _ a b => exact (a k).add (b k)

theorem constant (c : ℝ) (n : ℕ) : Terms n (fun _ _ => c) := by
  rw [show (fun (_ _ : ℝ) => c) = term c 0 0 by funext;simp [term]]
  exact .one c le_rfl (by omega) (by omega)

theorem times_atom (c : ℝ) (l : a ≤ e) (h : e ≤ 2*a) (b : 2*a ≤ n) (x : Terms m f) :
    Terms (n+m) (fun p u => term c a e p u * f p u) := by
  induction x with
  | @one d i j k r y z =>
    have v : (fun p u => term c a e p u * term d i j p u) =
        term (c*d) (a+i) (e+j) := by
      funext p u
      simp only [term,pow_add]
      ring
    rw [v]
    exact .one _ (by omega) (by omega) (by omega)
  | add _ _ q t =>
    simp only [mul_add]
    exact q.add t

theorem Terms.mul (x : Terms n f) (y : Terms m g) :
    Terms (n+m) (fun p u => f p u * g p u) := by
  induction x with
  | one c l h b => exact times_atom c l h b y
  | add _ _ b c =>
    simp only [add_mul]
    exact b.add c

theorem Terms.smul (x : Terms n f) (c : ℝ) :
    Terms n (fun p u => c * f p u) := by
  simpa only [zero_add] using (constant c 0).mul x

theorem Terms.sub (x : Terms n f) (y : Terms n g) :
    Terms n (fun p u => f p u - g p u) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using x.add (y.smul (-1))

end ClockNetwork.LagMoment
