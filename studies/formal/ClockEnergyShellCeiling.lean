import Formal.ClockEnergyShellExact

/-!
Even entanglement cannot give a joint event more weight
than the probability of its energy sector. The two
independent bounds meet at leakage one half.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}
variable {A : X → ℝ} {B : Y → ℝ} {E : ℝ}

theorem trace_ensemble {σ : Mat Z} (h : State σ) :
    ∃ v : Z → Z → ℂ, σ = ensemble (fun _ => 1) v ∧ ∑ i, weight (v i) = 1 := by
  obtain ⟨v,e⟩ := ProgramPacking.rays h.positive
  refine ⟨v,by simp [ensemble,e],?_⟩
  apply Complex.ofReal_injective
  have t := h.normalized
  rw [e,Matrix.trace_sum] at t
  simpa only [trace_ray,Complex.ofReal_sum,Complex.ofReal_one] using t

theorem available (D : Z → Prop) {σ : Mat Z} (h : State σ) :
    outsideMass D σ + outsideMass (fun z => ¬D z) σ = 1 := by
  obtain ⟨v,rfl,e⟩ := trace_ensemble h
  rw [spill_sum,spill_sum,← sum_add_distrib]
  apply Eq.trans _ e
  refine sum_congr rfl fun z _ => ?_
  simpa [spill,add_comm] using partition D (v z)

theorem range (A : X → ℝ) (B : Y → ℝ) (E s : ℝ) (h : State ρ) (g : Effect M) :
    selected M ρ A B E s ∈ Set.Icc 0 (1-leakage A B E ρ) := by
  obtain ⟨v,rfl,e⟩ := trace_ensemble h
  let D := shell A B E
  have w (x : X × Y) : weight (part D (delay A s) * v x) = weight (part D (v x)) := by
    have u : delay A s = localPhase (Y:=Y) (lhs A B E) (ticks A B E s) := (action ..).symm
    rw [u,masked,remains _ _ (phases A B E s)]
  rw [selected,integrate,leakage,spill_sum]
  refine ⟨sum_nonneg fun _ _ => mul_nonneg zero_le_one (g.lower _),?_⟩
  rw [le_sub_iff_add_le,← sum_add_distrib]
  apply le_trans _ e.le
  refine sum_le_sum fun i _ => ?_
  simp only [one_mul]
  apply le_trans _ (partition D (v i)).le
  exact add_le_add_right (g.upper _ |>.trans_eq (w i)) _

theorem minimum (A : X → ℝ) (B : Y → ℝ) (E s t : ℝ) (h : Separable ρ) (g : Effect M) :
    |selected M ρ A B E s - selected M ρ A B E t| ≤
      min (leakage A B E ρ) (1-leakage A B E ρ) := by
  refine le_min (restricted A B E s t h g) ?_
  obtain ⟨a,b⟩ := range A B E s (valid h) g
  obtain ⟨c,d⟩ := range A B E t (valid h) g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ClockNetwork.EnergyShell
