import Formal.ClockLotFrameCenter

/-!
The entire lottery has a single expansion with the maximal ticket cost. Projection is real linear, and it vanishes identically below three ports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindFrame (repeatOn)
open BlindStep (Pattern width)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → Pattern}
variable {U V W : Mat Lab} {p t a : ℝ} {d : I → ℝ}
variable {A B : Bank L}
open BlindFrame (plain value pair)
variable {G : Game} {R : Bank G.pattern}
variable {n : ℕ} {S T : Set ℝ}
open BlindCost (Form project)
open LagMoment (Terms)
variable {F : ℝ → ℝ → ℂ}

def trace (G : Game) (R : Bank G.pattern) (p t : ℝ) :=
  ∑ i, (G.prob i:ℂ) * BlindCost.trace (R i) (G.pattern i).label p t

theorem form (u : G.cap n) (b : FixedBank G R) : Form n (trace G R) := by
  unfold trace
  apply BlindCost.finset
  intro i
  have w := BlindCost.matrix (G.pattern i).label (R:=R i)
    (fun x y h => BlindFrame.balanced (b i) h)
  exact (w.raise (u i)).smul _

theorem linear (G : Game) (R : Bank G.pattern) (p t : ℝ) :
    BlindCost.project (trace G R) p t = odd G R p t := by
  simp only [BlindCost.project,BlindFrame.antisym,trace,Complex.re_sum,
    Complex.re_ofReal_mul,← sum_sub_distrib]
  rw [odd]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [BlindFrame.signal,BlindFrame.antisym,mul_sub]
  rfl

theorem small (u : Form n F) (k : n < 3) (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    BlindCost.project F p t = 0 := by
  induction u with
  | @atom c i j m n f w b =>
    rw [BlindCost.odd_odd _ _ _ w]
    by_cases e : j = 0
    · simp [e]
    simp [show i = 0 by omega]
  | add _ _ a b =>
    specialize a k
    specialize b k
    simp only [BlindCost.project,BlindFrame.antisym,Complex.add_re] at a b ⊢
    linarith
  | agree _ e x =>
    have j : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
    specialize x k
    simp only [BlindCost.project,BlindFrame.antisym,e p h,e (1-p) j] at x
    exact x

theorem reduction (u : G.cap n) :
    ∃ F, Form n F ∧ ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t, WinsAt G p t → 0 < BlindCost.project F p t := by
  obtain ⟨B,b,h⟩ := common G
  exact ⟨trace G B,form u b,fun p v t w => by rw [linear];exact h p v t w⟩

end ClockNetwork.LotFrame
