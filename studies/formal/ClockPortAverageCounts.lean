import Formal.ClockPortAverageFrame

/-!
Each diagonal phase probes a single occupation number. Every nonzero entry of a collective invariant therefore preserves the whole occupation vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}

def count (u : I → X) (a : X) := #{i | u i = a}

theorem grouped (u : I → X) (f : X → ℂ) :
    (∏ i, f (u i)) = ∏ a, f a ^ count u a := by
  rw [← prod_fiberwise' univ u f]
  simp only [prod_const,count]

theorem separate {m n : ℕ} (p : m < n) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ z^m ≠ z^n := by
  let k := n-m
  have a : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt p
  let z := ToneRead.spin (Real.pi / k)
  have u : ‖z‖ = 1 := ToneRead.unit _
  have q : z^k = -1 := by
    unfold z
    rw [ToneRead.power,mul_div_cancel₀ _ a]
    exact Complex.ext (by simp [(ToneRead.components _).1]) (by simp [(ToneRead.components _).2])
  refine ⟨z,by rw [Complex.normSq_eq_norm_sq,u,one_pow],fun e => ?_⟩
  have g : z^m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [u];norm_num))
  rw [show n=m+k by unfold k;omega,pow_add,q] at e
  exact (by norm_num : (1:ℂ) ≠ -1) (mul_left_cancel₀ g (by rw [mul_one];exact e))

theorem diagonal_entry (h : Fixed (group X I) R) {u v : I → X} (p : R u v ≠ 0)
    (f : X → ℂ) (q : ∀ i, Complex.normSq (f i) = 1) :
    (∏ i, f (u i)) = ∏ i, f (v i) := by
  have k := h _ ⟨diag f,ReturnTwist.diagonal_unit q,rfl⟩
  rw [diagonal] at k
  exact UnitaryAverage.diagonal (Z:=I → X) (d:=tensor (fun _ : I => f)) k p

theorem powers (h : Fixed (group X I) R) {u v : I → X} (p : R u v ≠ 0)
    (a : X) {z : ℂ} (e : Complex.normSq z = 1) :
    z ^ count u a = z ^ count v a := by
  let f (i : X) := if i=a then z else 1
  have l : ∀ i, Complex.normSq (f i) = 1 := by
    intro i
    unfold f
    split <;> simp [e]
  have w (x : I → X) : (∏ i, f (x i)) = z ^ count x a := by
    simp only [f,count,← prod_filter,prod_const]
  rw [← w,← w]
  exact diagonal_entry h p f l

theorem counts (h : Fixed (group X I) R) {u v : I → X} (p : R u v ≠ 0)
    (a : X) : count u a = count v a := by
  rcases lt_trichotomy (count u a) (count v a) with r|r|r
  · obtain ⟨_,q,e⟩ := separate r
    exact (e (powers h p a q)).elim
  · exact r
  obtain ⟨_,q,e⟩ := separate r
  exact (e (powers h p a q).symm).elim

end ClockNetwork.PortAverage
