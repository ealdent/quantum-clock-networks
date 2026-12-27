import Formal.ClockBatchReadResult

/-!
Real expressions of bounded polynomial degree on the population interval. Only the values on the interval are constrained.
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

def Degree (n : ℕ) (f : ℝ → ℝ) :=
  ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, P.eval x = f x

theorem constant (x : ℝ) (n : ℕ) : Degree n (fun _ => x) :=
  ⟨C x,by simp,fun t _ => eval_C⟩

theorem Degree.agree (h : Degree n f) (r : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = g x) : Degree n g := by
  obtain ⟨P,d,e⟩ := h
  exact ⟨P,d,fun t p => (e t p).trans (r t p)⟩

theorem Degree.raise (h : Degree n f) (d : n ≤ m) : Degree m f := by
  obtain ⟨P,v,e⟩ := h
  exact ⟨P,v.trans d,e⟩

theorem Degree.add (h : Degree n f) (k : Degree n g) : Degree n (fun x => f x + g x) := by
  obtain ⟨P,v,e⟩ := h
  obtain ⟨Q,w,d⟩ := k
  exact ⟨P+Q,natDegree_add_le_of_degree_le v w,fun x a => by rw [eval_add,e x a,d x a]⟩

theorem Degree.sub (h : Degree n f) (k : Degree n g) : Degree n (fun x => f x - g x) := by
  obtain ⟨P,v,e⟩ := h
  obtain ⟨Q,w,d⟩ := k
  exact ⟨P-Q,(natDegree_sub_le _ _).trans (max_le v w),fun x a => by rw [eval_sub,e x a,d x a]⟩

theorem Degree.front (h : Degree n f) : Degree (n+1) (fun x => x*f x) := by
  obtain ⟨P,v,e⟩ := h
  exact ⟨X*P,natDegree_mul_le.trans (by rw [natDegree_X];omega),fun x a =>
    by rw [eval_mul,eval_X,e x a]⟩

theorem Degree.pair (h : Degree n f) : Degree (n+2) (fun x => x*(1-x)*f x) := by
  apply ((h.front.raise (Nat.le_succ _)).sub h.front.front).agree
  intro x _
  ring

theorem sum (s : Finset J) {k : J → ℝ → ℝ} (h : ∀ i ∈ s, Degree n (k i)) :
    Degree n (fun x => ∑ i ∈ s, k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant 0 n
  | @insert i s u ih =>
    simp only [sum_insert u]
    exact (h i (mem_insert_self _ _)).add (ih (fun j m => h j (mem_insert_of_mem m)))

end ClockNetwork.PortPoly
