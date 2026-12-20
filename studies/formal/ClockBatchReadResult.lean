import Formal.ClockBatchReadRates

/-!
A single conserved test suffices with any requested confidence. If the reflection condition fails even unrestricted effects have no uniform advantage for any finite calendar.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}
variable {P : Operator (I → X)} {Q R : Operator (J → X)}
open OddPath (Family table observe)
open ClockTrials (Law step report repeatAt)
variable {D E : Law Bool Bool} {u : Bool × ℝ}
variable {l : Layout} {n : ℕ} {Z : Type} [Fintype Z]
open OddPath (path reverse)
open OddTrial (response Robust)
open UnitaryClock (Model total)
open ShellSign (Allowed)
open Filter Topology
variable {U : Mat X} {C : Model U} {W : Mat (X × X)} {A₀ : Type} {f : A₀ → X → ℂ}
variable {q : Z → Bool × ℝ} {d : (Z → ℝ) → Bool} {v : ℝ}

def OnGrid (l : Layout) (r : Set ℝ) :=
  ∀ k, ∃ t ∈ r, ∃ j, l.date k = OddProbe.slots t j

theorem confidence (e : Normal f) (u : ClockTrials.Stable (response C f) Prod.snd q) :
    ∃ δ > (0:ℝ), ∀ n : ℕ, 0 < n → ∃ l : Layout, size l = 3*Fintype.card Z*n ∧
      (∀ k, ∃ i j, l.date k = OddProbe.slots (q i).2 j) ∧
      Attains C f l.date (1 - (Fintype.card Z:ℝ)*(2*Real.exp (-2*n*δ^2))) := by
  obtain ⟨d,δ,b,g⟩ := ClockTrials.guarantee (OddTrial.valid C e) u
  exact ⟨δ,b,fun n p => physical e (g n p)⟩

theorem finite [Fintype A₀] (e : Normal f) (h : OddTrial.NoFlip C f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∀ n : ℕ, 0 < n →
      ∃ l : Layout, size l = 6*n ∧ OnGrid l {t} ∧
        Attains C f l.date (1 - 4*Real.exp (-2*n*δ^2)) := by
  filter_upwards [OddTrial.finite C e] with t g
  obtain ⟨δ,b,d⟩ := confidence e (g.mp h)
  refine ⟨δ,b,fun n p => ?_⟩
  obtain ⟨l,y,r,c⟩ := d n p
  refine ⟨l,by simpa using y,?_,?_⟩
  · intro k
    obtain ⟨_,j,q⟩ := r k
    exact ⟨t,rfl,j,q⟩
  rw [Fintype.card_bool,Nat.cast_ofNat,← mul_assoc] at c
  norm_num at c ⊢
  exact c

theorem necessary {s : I → ℝ} (h : Attains C f s v) (d : 1/2 < v) : Robust C f := by
  obtain ⟨M,_,g⟩ := h
  apply OddPath.arbitrary s M d
  intro i a W w
  have z := g i a W w
  have p := z true
  have n := z false
  simp only [success,outcome,Bool.false_eq_true,if_true,if_false] at p n
  rw [ShellSign.outcome]
  linarith

theorem classification (C : Model U) (e : Normal f) {r : Set ℝ}
    (p : ∃ᶠ t in 𝓝[>] (0:ℝ), t ∈ r) :
    Robust C f ↔ ∀ ε : ℝ, 0 < ε → ∃ l : Layout, OnGrid l r ∧ Attains C f l.date (1-ε) := by
  constructor
  · intro h ε b
    obtain ⟨s,m,d,g⟩ := (OddTrial.schedule_iff C e p).mp h
    obtain ⟨n,_,u⟩ := g ε b
    obtain ⟨l,_,w,y⟩ := physical e u
    refine ⟨l,?_,y⟩
    intro k
    obtain ⟨i,j,a⟩ := w k
    exact ⟨i.val.2,m _ i.property,j,a⟩
  intro h
  obtain ⟨_,_,a⟩ := h (1/4) (by norm_num)
  exact necessary a (by norm_num)

end ClockNetwork.BatchRead
