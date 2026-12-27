import Formal.ClockPortReadRealize

/-!
Separate a given family of allowed populations. An unrestricted reader can pick arbitrary dates and need only beat chance averaged over the signs. The constructed effect conserves energy and wins separately on both.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → ℝ} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ}

def Reads (S : Set ℝ) (n : ℕ) :=
  ∃ l : Layout, BatchRead.size l ≤ n ∧
    ∃ M, Effect M ∧ ∀ p ∈ S, Wins l.date M p

def SignTest (S : Set ℝ) (n : ℕ) :=
  ∃ P : ℝ[X], Witness n P ∧ ∀ p ∈ S, 0 < P.eval p

def Joint (S : Set ℝ) (t : ℝ) (n : ℕ) :=
  ∃ l : Layout, BatchRead.size l ≤ n ∧ BatchRead.OnGrid l {t} ∧
    ∃ M, Fits M ∧ ∀ p ∈ S, ∀ a W, Allowed (UnitaryClock.total OddFlip.clock) W →
      ∀ b, 1/2 < BatchRead.success OddFlip.clock (qubit p) l.date M a W b

variable {S : Set ℝ}

theorem lower (s : S ⊆ Set.Icc (0:ℝ) 1) (r : Reads S n) : SignTest S n := by
  obtain ⟨l,d,M,_,y⟩ := r
  obtain ⟨P,b,h⟩ := PortPoly.witness l.date M
  exact ⟨P,b.raise d,fun p e => h p (s e) (y p e)⟩

theorem minimum (e : S.Nonempty) (r : SignTest S n) : 3 ≤ n := by
  obtain ⟨p,h⟩ := e
  obtain ⟨P,b,y⟩ := r
  by_contra! g
  have m := y p h
  rw [(b.raise (show n ≤ 2 by omega)).small,eval_zero] at m
  exact lt_irrefl _ m

theorem upper (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) (r : SignTest S n) : Joint S t n := by
  have x := minimum e r
  obtain ⟨P,b,y⟩ := r
  let k := (n-3)/2
  have m : 2*k+3 ≤ n ∧ n ≤ 2*k+4 := by unfold k;omega
  obtain ⟨δ,p,z⟩ := universal h k (b.raise m.2)
  obtain ⟨M,w,a⟩ := z δ (abs_of_pos p).le
  refine ⟨layout t k,(count t k).le.trans m.1,locations t k,M,w,?_⟩
  intro q j v W f c
  obtain ⟨o,l⟩ := a q (s j) v W f
  have v₀ := mul_pos p (y q j)
  unfold state at o l
  cases c <;> simp only [BatchRead.success,BatchRead.outcome,Bool.false_eq_true,if_true,if_false,o,l] <;>
    linarith

theorem forget (r : Joint S t n) : Reads S n := by
  obtain ⟨l,d,_,M,g,h⟩ := r
  refine ⟨l,d,M,g.1,fun p j a W w => ?_⟩
  have b := h p j a W w true
  have z := h p j a W w false
  simp only [BatchRead.success,BatchRead.outcome,Bool.false_eq_true,if_true,if_false] at b z
  unfold ShellSign.outcome
  linarith

theorem criterion (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    (Reads S n ↔ SignTest S n) ∧ (SignTest S n ↔ Joint S t n) :=
  ⟨⟨lower s,fun w => forget (upper s e h w)⟩,⟨upper s e h,fun w => lower s (forget w)⟩⟩

end ClockNetwork.PortRead
