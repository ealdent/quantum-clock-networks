import Formal.ClockLotSignFactors

/-!
The comparison polynomial criterion is necessary and sufficient for arbitrary nonempty step and population sets when the choice of labels may be randomized independently.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindStep (Pattern Signal)
open LotFrame (Game Ticket Reads Physical Test)
open LagMoment (Terms)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {d : I → Fin 3} {W : Mat Lab}
variable {G H : Game} {p t a u b : ℝ} {n m k i j : ℕ} {S T : Set ℝ}
variable {f g : ℝ → ℝ → ℝ}

theorem realize (h : Terms n f) :
    Blend (n+3) (fun t p => PortRead.factor t * (PortPoly.skew p * f p (PortRead.gain t))) := by
  induction h with
  | @one c a e n l v b =>
    have k := Blend.basic (n:=3) (by simp) BlindStep.triple
    apply (((k.monomial a e l v).smul c).raise (by omega)).agree
    intro t p
    rw [LagMoment.term]
    ring
  | add _ _ x y => exact (x.add y).agree (by intros;ring)

theorem sufficient (s : S ⊆ Set.Icc (0:ℝ) 1) (v : T ⊆ Set.Ioo (0:ℝ) π)
    (g : Test S T n) : Physical S T n := by
  obtain ⟨h,f,w,q⟩ := g
  obtain ⟨b,u,r⟩ := build ((realize w).raise (Nat.sub_add_cancel h).le)
  obtain ⟨G,c,j,m⟩ := r b (abs_of_pos u).le
  refine ⟨G,c,j,fun p y t z a W d => ?_⟩
  obtain ⟨x,k⟩ := m t (v z) p (s y) a W d
  rw [x,k]
  have e := mul_pos u (mul_pos (PortRead.gains (v z)).2 (q p y t z))
  exact ⟨sub_lt_self _ e,lt_add_of_pos_right _ e⟩

theorem criterion (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (v : T ⊆ Set.Ioo (0:ℝ) π) (c : T.Nonempty) (n : ℕ) :
    (Reads S T n ↔ Test S T n) ∧ (Physical S T n ↔ Test S T n) :=
  ⟨⟨LotFrame.necessary s e v c,fun h => LotFrame.forget (sufficient s v h)⟩,
    ⟨fun h => LotFrame.necessary s e v c (LotFrame.forget h),sufficient s v⟩⟩

end ClockNetwork.LotSign
