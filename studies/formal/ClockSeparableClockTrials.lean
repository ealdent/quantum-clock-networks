import Formal.ClockSeparableClockRange

/-!
The ideal decoder can be calibrated to the common scale.
The sixteenfold price is a sufficient Hoeffding bound for
independent copies. Every no outcome is counted.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}
variable {modes : I → Bool → ℂ} {levels : I → ℝ}

def observed (r : ℝ) (ρ : Mat Joint) (f : Bool) : Table Bool :=
  fun j s => BinaryStates.probability (detector r j (signed f s)) ρ

def decoder (p q : ℕ) (β : ℝ) (w : Index → ℝ) :=
  ToneRead.answer p q β (fun i => 4*w i)

theorem model (h : Rescaled r β t (1/4) ρ) (f : Bool) (j : Bool) (s : ℝ) :
    observed r ρ f j s = (1/4) * data r β t f j s := h j (signed f s)

theorem admissible (h : Rescaled r β t (1/4) ρ) (f : Bool) : Valid (observed r ρ f) := by
  intro j s
  rw [model h]
  obtain ⟨a,b⟩ := DualTone.admissible r β t f j s
  exact ⟨by linarith,by linarith⟩

theorem rescale {w : Index → ℝ} (h : Rescaled r β t (1/4) ρ)
    (a : ∀ i, |w i - ClockTrials.read (ask r) (observed r ρ f) i| ≤ Real.sin δ / 12) :
    ∀ i, |4*w i - DualTone.trace r β t f i| ≤ Real.sin δ/3 := by
  intro i
  specialize a i
  rw [ClockTrials.read,model h] at a
  rw [DualTone.trace,ClockTrials.read]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1],by linarith [(abs_le.mp a).2]⟩

theorem algorithm (b : 0 < p) (d : 0 < q) (h : Rescaled ((p:ℝ)/q) β t (1/4) ρ)
    (m : 0 < DualTone.radius p q β) (k : 0 < n) (f : Bool) :
    1 - failure n (DualTone.radius p q β) ≤
      run (ask ((p:ℝ)/q)) (decoder p q β) (16*n) (observed ((p:ℝ)/q) ρ f) f := by
  have e := DualTone.positive (radius_range _ d _) m
  have a := success (ask ((p:ℝ)/q)) (decoder p q β) (admissible h f)
    (by positivity : 0 < 16*n) (by positivity : 0 < Real.sin (DualTone.radius p q β)/12) f
    (fun _ l => ToneRead.decide_direction b d m (rescale h l)) univ.toList 0 (by simp)
  apply le_trans _ a
  rw [length_toList,card_univ,show Fintype.card Index = 4 by decide]
  unfold DualTone.failure
  push_cast
  exact le_of_eq (by ring_nf)

theorem operational (b : 0 < p) (d : 0 < q) (m : 0 < DualTone.radius p q β) (t : ℝ) :
    ∃ ρ, Physical ((p:ℝ)/q) ρ ∧ Separable ρ ∧ Rescaled ((p:ℝ)/q) β t (1/4) ρ ∧
      ∀ n : ℕ, 0 < n → ∀ f,
        1 - failure n (DualTone.radius p q β) ≤
          run (ask ((p:ℝ)/q)) (decoder p q β) (16*n) (observed ((p:ℝ)/q) ρ f) f := by
  obtain ⟨ρ,a,c,h⟩ := (quarter (by positivity : 0 < (p:ℝ)/q) β t (1/4)).2.mpr
    ⟨by norm_num,le_rfl⟩
  exact ⟨ρ,a,c,h,fun _ k => algorithm b d h m k⟩

end ClockNetwork.SeparableClock
