import Formal.ClockCircuitReadMinimal

/-!
A missing vector and its deletion lifts supply a
range vector on any two chosen coordinates. Its support
is only prescribed on S. Any multiplier separating those
two coordinates takes it out of the restricted range.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircuitRead
open Readout Resonance Register Offset Apparatus Grouped

open Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

theorem pair (h : Missing ρ S v) (a : i ∈ S) (b : j ∈ S) (n : i ≠ j) :
    ∃ u, op ρ u i ≠ 0 ∧ ∀ k ∈ S, k ≠ i → k ≠ j → op ρ u k = 0 := by
  obtain ⟨r,p⟩ := h.rest i a
  obtain ⟨t,q⟩ := h.rest j b
  refine ⟨r-t,?_,fun k z e g => ?_⟩
  · rw [map_sub,Pi.sub_apply,q i (mem_erase.mpr ⟨n,a⟩)]
    exact sub_ne_zero.mpr (mismatch h p)
  rw [map_sub,Pi.sub_apply,p k (mem_erase.mpr ⟨e,z⟩),q k (mem_erase.mpr ⟨g,z⟩),sub_self]

theorem changed (h : Missing ρ S v) (a : i ∈ S) (b : j ∈ S) {g : Z → ℂ}
    (c : g i ≠ g j) : ∃ u, op ρ u i ≠ 0 ∧ ¬ Reach ρ S (fun k => g k * op ρ u k) := by
  obtain ⟨u,m,p⟩ := pair h a b (fun e => c (congrArg g e))
  refine ⟨u,m,?_⟩
  rintro ⟨r,q⟩
  have z := no_axis (w := r - g j • u) h a (by
    intro k e
    obtain ⟨l,t⟩ := mem_erase.mp e
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,q k t]
    dsimp only
    by_cases f : k = j
    · rw [f,sub_self]
    rw [p k t l f,mul_zero,mul_zero,sub_self])
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,q i a,← sub_mul] at z
  exact mul_ne_zero (sub_ne_zero.mpr c) m z

theorem twist (h : Minimal F ρ S) (a : i ∈ S) (b : j ∈ S) {g : ℝ → ℂ}
    (c : g (F i) ≠ g (F j)) (l : g (F i) ≠ 0) :
    ∃ u, g (F i) * op ρ u i ≠ 0 ∧ Missing ρ S (fun k => g (F k) * op ρ u k) := by
  obtain ⟨_,r⟩ := missing h
  obtain ⟨u,m,p⟩ := changed (g := g ∘ F) r a b c
  exact ⟨u,mul_ne_zero l m,p,fun k e => h.proper _ (erase_ssubset e) g u⟩

theorem level (h : Minimal F ρ S) (p : ExchangeRead.Stationary H ρ) :
    ∀ i ∈ S, ∀ j ∈ S, H i = H j := by
  intro i a j b
  by_contra c
  obtain ⟨_,r⟩ := missing h
  obtain ⟨u,_,m⟩ := changed (g := fun z => (H z : ℂ)) r a b (by dsimp only;exact_mod_cast c)
  exact m (smaller (by_energy p) (subset_univ S) (fun x => x) u)

end ClockNetwork.CircuitRead
