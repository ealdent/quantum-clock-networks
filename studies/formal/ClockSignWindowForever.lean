import Formal.ClockSignWindowPropagate

/-!
One basis matching every time defeats every experiment on finitely many labelled dates, including repeated dates, arbitrarily late and nonconsecutive selections.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

theorem all_vectors (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (h : Strip d f g c) :
    ∃ U, BasisChange U ∧ ∀ i, U *ᵥ f i = c i • g i := by
  obtain ⟨U,e,m⟩ := begin_frame h
  refine ⟨U,e,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n d with l|l
    · exact m n l
    exact advance u v b h e l ih

theorem forever (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (h : Strip d f g c) : RayFrame.Same f g := by
  obtain ⟨U,e,m⟩ := all_vectors u v b h
  refine ⟨U,e,fun i => ?_⟩
  rw [send,m,Quadrature.scaled,h.1 i,one_smul]

theorem choice {I : Type} (h : RayFrame.Same f g) (k : I → ℕ) :
    RayFrame.Same (f ∘ k) (g ∘ k) := by
  obtain ⟨U,e,m⟩ := h
  exact ⟨U,e,fun i => m (k i)⟩

theorem never {I : Type} [Fintype I] (h : RayFrame.Same f g) (k : I → ℕ)
    (M : Operator (I → X)) :
    ∃ U, BasisChange U ∧ RayFrame.chance M (f ∘ k) (g ∘ k) U ≤ 1/2 :=
  blocked (choice h k) M

theorem first (u : Orbit f) (b : Fintype.card X ≤ d) :
    ∃ t, 0 < t ∧ t ≤ d ∧ lag f t ≠ 0 ∧ ∀ i, 0 < i → i < t → lag f i = 0 := by
  have a : ∃ t, 0 < t ∧ t ≤ d ∧ lag f t ≠ 0 := by
    by_contra! h
    have q : dot (f d) (f d) = 0 := by
      apply past u b le_rfl
      intro i p _
      have e := stationary u i (d-i)
      rw [Nat.add_sub_of_le p.le,h _ (by omega) (by omega)] at e
      rw [← dual,e,map_zero]
    simp [u.normal d] at q
  obtain ⟨x,y,z⟩ := Nat.find_spec a
  refine ⟨_,x,y,z,?_⟩
  intro j p e
  by_contra n
  exact Nat.find_min a e ⟨p,by omega,n⟩

end ClockNetwork.SignWindow
