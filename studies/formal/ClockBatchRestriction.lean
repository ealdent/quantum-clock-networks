import Formal.ClockBatchSchedule

/-!
Test invariance of the restricted column space. Multiplying
every coordinate by a scalar function of the local energy
must leave the possible restricted amplitudes unchanged
in the sense of inclusion. The subset need not itself be
a total-energy sector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def Reach (ρ : Mat Z) (S : Finset Z) (v : Z → ℂ) :=
  ∃ u, ∀ i ∈ S, op ρ u i = v i

def Stable (F : Z → ℝ) (ρ : Mat Z) (S : Finset Z) :=
  ∀ (g : ℝ → ℂ) (v : Z → ℂ), Reach ρ S (fun i => g (F i) * op ρ v i)

def Fails (F : Z → ℝ) (ρ : Mat Z) (S : Finset Z) :=
  ¬Stable F ρ S

def Enough (F : Z → ℝ) (ρ : Mat Z) (n : ℕ) :=
  ∃ S : Finset Z, S.card ≤ n ∧ Fails F ρ S

theorem constant (g : ∀ i ∈ S, ∀ j ∈ S, F i = F j) : Stable F ρ S := by
  intro f u
  rcases S.eq_empty_or_nonempty with e|⟨i,p⟩
  · exact ⟨u,by simp [e]⟩
  refine ⟨f (F i) • u,fun j h => ?_⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul,g i p j h]

theorem spans (k : Fails F ρ S) : ∃ i ∈ S, ∃ j ∈ S, F i ≠ F j := by
  by_contra! g
  exact k (constant g)

theorem two (k : Fails F ρ S) : 2 ≤ S.card := by
  obtain ⟨i,u,j,v,h⟩ := spans k
  exact one_lt_card.mpr ⟨i,u,j,v,fun e => h (e ▸ rfl)⟩

theorem at_least_two {n : ℕ} (p : Enough F ρ n) : 2 ≤ n := by
  obtain ⟨S,b,k⟩ := p
  exact (two k).trans b

theorem smaller (h : Stable F ρ S) (r : R ⊆ S) : Stable F ρ R := by
  intro g v
  obtain ⟨u,k⟩ := h g v
  exact ⟨u,fun i p => k i (r p)⟩

theorem all : Enough F ρ (Fintype.card Z) ↔ Fails F ρ univ := by
  constructor
  · rintro ⟨S,_,h⟩ k
    exact h (smaller k (subset_univ _))
  exact fun k => ⟨univ,(card_univ).le,k⟩

theorem invertible (h : Function.Surjective (op ρ)) (F : Z → ℝ) :
    Stable F ρ univ := by
  intro g u
  obtain ⟨v,e⟩ := h (fun i => g (F i) * op ρ u i)
  exact ⟨v,fun _ _ => congrFun e _⟩

end ClockNetwork.Batch
