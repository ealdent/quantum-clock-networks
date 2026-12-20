import Formal.ClockEpochSingle

/-!
If the occupied coherences admit no pair-sum collision
apart from exchange, the worst-case real origin gives
the same optimum as arbitrary common diagonal phases.
A Sidon spectrum on the support is sufficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def Separated (F : Z → ℝ) (ρ : Mat Z) :=
  ∀ x y : Z × Z, ρ y.1 x.1 ≠ 0 → ρ y.2 x.2 ≠ 0 →
    gather F y = gather F x → x=y ∨ y=x.swap

def SidonOn (F : Z → ℝ) (P : Z → Prop) :=
  ∀ x y : Z × Z, P x.1 → P x.2 → P y.1 → P y.2 →
    gather F y = gather F x → x=y ∨ y=x.swap

omit [Fintype Z] in
theorem sufficient {P : Z → Prop} (g : SidonOn F P)
    (h : ∀ i j, ρ i j ≠ 0 → P i ∧ P j) : Separated F ρ :=
  fun x y a b => g x y (h _ _ a).2 (h _ _ b).2 (h _ _ a).1 (h _ _ b).1

omit [Fintype Z] in
theorem clears (g : Separated F ρ) {u : J → ℝ} (h : Removes (gather F) u) :
    Clears (fun k => ExchangeRead.phase F (u k)) ρ := by
  intro x y a b p q
  apply pair_law F u h
  intro e
  exact (g x y p q e).elim a b

theorem at_origin (F : Z → ℝ) (ρ : Mat Z) (M : Operator (Z × Z)) (t s : ℝ)
    (f : Bool) :
    win M F (rotate (ExchangeRead.phase F t) ρ) 0 s f = win M F ρ t s f := by
  simp only [win,origin,add_zero]

theorem sidon (h : State ρ) (a : ExchangeRead.Stationary H ρ) (u : Separated F ρ)
    (s c : ℝ) :
    let p := (1+contrast F ρ s)/2
    let T := reader H F s
    (Effect T ∧ Legal H T ∧ ∀ t f, win T F ρ t s f = p) ∧
    ∀ M : Operator (Z × Z), Effect M → ∃ t ≥ c,
      fair M F ρ t s ≤ p ∧ ∃ f, win M F ρ t s f ≤ p := by
  refine ⟨⟨valid H F s,laws H F s,fun t f => ExchangeRead.success h a F t s f⟩,fun M b => ?_⟩
  obtain ⟨I,_,_,v,z,l⟩ := late (gather F) c
  obtain ⟨k,g⟩ := alternative h b (fun _ => unit _ _) (clears u l) F 0 s
  have r : fair M F ρ (v k) s ≤ (1+contrast F ρ s)/2 := by
    simpa only [ExchangeRead.fair,at_origin] using g
  obtain ⟨f,e⟩ := some_sign M F ρ (v k) s
  exact ⟨v k,z k,r,f,e.trans r⟩

end ClockNetwork.Epoch
