import Formal.ClockPortPolyPeel

/-!
Subtract the leading skew response from the witness. The remaining witness costs two fewer ports. Degree two or less permits no nonzero witness.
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
variable {d : I → ℝ} {t : ℝ} {M : Operator (I → Lab)}
open CycleProbe (changeBasis)
variable {P Q : ℝ[X]}

theorem vanishing (n : ℕ) : Witness n 0 :=
  ⟨by simp,by simp,by simp⟩

theorem Witness.raise (w : Witness n P) (h : n ≤ m) : Witness m P :=
  ⟨w.degree.trans h,w.reverse,w.zero⟩

theorem Witness.small (w : Witness 2 P) : P = 0 := by
  obtain ⟨Q,e,b,h⟩ := w.factor (n:=0)
  have l := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero b)
  have a := h 0
  rw [l,eval_C,eval_C] at a
  have t : Q.coeff 0 = 0 := by linarith
  rw [e,l,t,map_zero,mul_zero]

theorem Witness.reduce (w : Witness (n+2) P) (h : 1 ≤ n) :
    ∃ (a : ℝ) (R : ℝ[X]), Witness n R ∧
      ∀ p, P.eval p = skew p * a + overlap p * R.eval p := by
  obtain ⟨Q,e,b,g⟩ := w.factor
  let a := Q.eval 0
  let L := C a * (1-C 2*X)
  have y (p : ℝ) : L.eval p = a*(1-2*p) := by
    simp only [L,eval_mul,eval_C,eval_sub,eval_one,eval_X]
  refine ⟨a,Q-L,⟨?_,?_,?_⟩,?_⟩
  · have d : L.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans
        natDegree_X.le)))
    exact (natDegree_sub_le _ _).trans (max_le b (d.trans h))
  · intro p
    rw [eval_sub,eval_sub,g,y,y]
    ring
  · rw [eval_sub,y]
    simp [a]
  intro p
  rw [e,eval_mul,at_point,eval_sub,y,skew]
  ring

end ClockNetwork.PortPoly
