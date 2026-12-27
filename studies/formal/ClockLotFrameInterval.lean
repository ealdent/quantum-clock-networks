import Formal.ClockLotFrameLower

/-!
Randomly varying the layout cannot lower the port cap when the hidden spacings include every sufficiently short step. The same common-average argument proves the known-step obstruction.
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

open Polynomial

theorem restrict {f : ℝ → ℝ → ℝ} (u : ℝ) (h : Terms n f) :
    ∃ P : ℝ[X], PortPoly.Witness (n+3) P ∧
      ∀ p, P.eval p = PortPoly.skew p * f p u := by
  induction h with
  | @one c a e k l q b =>
    obtain ⟨P,w,g⟩ := LagMoment.monomial (c*u^e) a
    refine ⟨P,w.raise (by omega),fun p => ?_⟩
    rw [g,LagMoment.term]
    ring
  | add _ _ x y =>
    obtain ⟨P,w,g⟩ := x
    obtain ⟨Q,v,j⟩ := y
    exact ⟨P+Q,LagMoment.together w v,fun p => by rw [eval_add,g,j,mul_add]⟩

theorem known (r : Test S T n) (k : t ∈ T) : PortRead.SignTest S n := by
  obtain ⟨h,f,w,g⟩ := r
  obtain ⟨P,b,y⟩ := restrict (PortRead.gain t) w
  exact ⟨P,b.raise (by omega),fun p q => by rw [y];exact g p q t k⟩

theorem interval (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (v : BlindCost.Short T) (n : ℕ) :
    (Reads S T n ↔ BlindCost.Feasible S n) ∧
    (Physical S T n ↔ BlindCost.Feasible S n) := by
  have j : Reads S T n → BlindCost.Feasible S n := by
    intro r
    obtain ⟨t,b,c⟩ := v.2
    have w := c (show t ∈ Set.Ioc (0:ℝ) t from ⟨b.1,le_rfl⟩)
    have k := necessary s e v.1 ⟨t,w⟩ r
    refine ⟨PortSet.necessary s (known k w),k.1,?_⟩
    obtain ⟨_,f,y,g⟩ := k
    intro x l o u
    have a := LagMoment.interval o y b (fun p h q i => g p (u h) q (c i))
    omega
  have a (h : BlindCost.Feasible S n) := one ((BlindCost.criterion s e v n).2.mpr h)
  exact ⟨⟨j,fun h => forget (a h)⟩,⟨fun h => j (forget h),a⟩⟩

end ClockNetwork.LotFrame
