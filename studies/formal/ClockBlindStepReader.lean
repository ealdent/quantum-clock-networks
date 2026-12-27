import Formal.ClockBlindStepPattern

/-!
One and the same conserved effect works for all populations, both signs and all spacings strictly between zero and π. Merely choosing the labels requires no numerical value of the step.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindStep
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
variable {d : I → Fin 3} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ → ℝ}
open PortRead (state prepared gain factor Response)
variable {i j : Fin 3} {S : Set ℝ}

def Reads (S T : Set ℝ) (n : ℕ) :=
  ∃ l : Pattern, width l ≤ n ∧ ∃ M, Effect M ∧
    ∀ p ∈ S, ∀ t ∈ T, Wins (date l.label t) M p

def Physical (S T : Set ℝ) (n : ℕ) :=
  ∃ l : Pattern, width l ≤ n ∧ ∃ M, Fits M ∧
    ∀ p ∈ S, ∀ t ∈ T, ∀ a W, Allowed (UnitaryClock.total OddFlip.clock) W → ∀ b,
    1/2 < BatchRead.success OddFlip.clock (qubit p) (date l.label t) M a W b

variable {T : Set ℝ}

theorem forget (h : Physical S T n) : Reads S T n := by
  obtain ⟨l,u,M,k,v⟩ := h
  refine ⟨l,u,M,k.1,fun p r t z a W g => ?_⟩
  have x := v p r t z a W g true
  have y := v p r t z a W g false
  simp only [BatchRead.success,BatchRead.outcome,if_true,Bool.false_eq_true,if_false] at x y
  unfold ShellSign.outcome
  linarith

theorem fixed (h : Reads S T n) (u : t ∈ T) : PortRead.Reads S n := by
  obtain ⟨l,k,M,w,r⟩ := h
  exact ⟨⟨l.Ports,l.finite,date l.label t⟩,k,M,w,fun p y => r p y t u⟩

theorem implement (h : T ⊆ Set.Ioo (0:ℝ) π) (s : S ⊆ Set.Icc (0:ℝ) 1)
    (r : PortRead.SignTest S (2*k+4)) (b : 4*k+3 ≤ n) : Physical S T n := by
  have j := PortSet.necessary s r
  obtain ⟨P,w,g⟩ := r
  obtain ⟨x,y,u⟩ := universal k w
  obtain ⟨M,m,f⟩ := u x (abs_of_pos y).le
  refine ⟨pattern k,(cost k).le.trans b,M,m,fun p c t i a W v z => ?_⟩
  obtain ⟨o,q⟩ := f t (h i) p (s c) a W v
  have d : 0 < weight k t p :=
    mul_pos (PortRead.gains (h i)).2 (pow_pos (positive (h i) ⟨(j p c).1,(j p c).2.1⟩) k)
  have l := mul_pos y (mul_pos d (g p c))
  unfold PortRead.state at o q
  cases z <;> simp only [BatchRead.success,BatchRead.outcome,if_true,Bool.false_eq_true,
    if_false,o,q] <;> linarith

theorem upper (h : T ⊆ Set.Ioo (0:ℝ) π) (d : PortSet.Separated S) (e : S.Nonempty)
    (c : PortSet.Bound S k) (b : 4*k+3 ≤ n) : Physical S T n := by
  obtain ⟨P,w,g,_⟩ := PortSet.build d e c
  exact implement h (fun _ s => PortCut.inside (d.active s)) ⟨P,w.raise (by omega),g⟩ b

theorem possible (h : T ⊆ Set.Ioo (0:ℝ) π) (a : T.Nonempty)
    (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty) :
    (∃ n, Reads S T n) ↔ (∃ n, Physical S T n) := by
  obtain ⟨t,g⟩ := a
  constructor
  · rintro ⟨n,r⟩
    obtain ⟨d,_,c⟩ := (PortSet.strict s e (h g) n).1.mp (fixed r g)
    exact ⟨_,upper h d e c le_rfl⟩
  rintro ⟨n,r⟩
  exact ⟨n,forget r⟩

end ClockNetwork.BlindStep
