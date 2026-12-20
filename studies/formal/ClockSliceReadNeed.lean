import Formal.ClockSliceReadBins
import Formal.ClockSliceReadDep

/-!
Without a varying phase ratio on some minimally dependent set within an energy sector, every silent effect stays silent on the other input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SliceRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}


def Conflict (W : Z → ℝ) (ρ : Mat Z) (g : Z → ℂ) :=
  ∃ S, Circuit ρ S ∧ Flat W S ∧ ¬Flat g S

def Possible (W : Z → ℝ) (ρ : Mat Z) (D E : Z → ℂ) :=
  ∃ T, Effect T ∧ Silent T W ρ D ∧ ∃ t, 0 < chance T W ρ E t

omit [Fintype Z] in
theorem nz (p : UnitPhases D) (i : Z) : D i ≠ 0 :=
  fun b => by simpa [b] using p i

theorem reverse (m : Conflict W ρ (E / D)) : Conflict W ρ (D / E) := by
  obtain ⟨S,c,h,g⟩ := m
  refine ⟨S,c,h,fun b => g ?_⟩
  intro i a j e
  simpa only [Pi.div_apply,inv_div] using congrArg Inv.inv (b i a j e)

theorem span (b : ¬Conflict W ρ (E / D)) (z : ℝ) (v : Z → ℂ) :
    Reach ρ (univ.filter fun i => W i = z) (E / D * op ρ v) := by
  by_contra a
  obtain ⟨S,q,c,r⟩ := obstruction.mp ⟨v,a⟩
  exact b ⟨S,c,fun i p j h =>
    ((mem_filter.mp (q p)).2).trans (mem_filter.mp (q h)).2.symm,r⟩

theorem transfer (h : State ρ) (p : UnitPhases D) (q : UnitPhases E) (g : Effect T)
    (a : Silent T W ρ D) (b : ¬Conflict W ρ (E / D)) : Silent T W ρ E := by
  rw [bins h p g] at a
  rw [bins h q g]
  intro z v
  obtain ⟨u,r⟩ := span b z v
  have e : clip W z (E * op ρ v) = clip W z (D * op ρ u) := by
    funext i
    by_cases c : W i = z
    · simp only [clip,c,if_true,Pi.mul_apply,r i (mem_filter.mpr ⟨mem_univ _,c⟩),
        Pi.div_apply,← mul_assoc,mul_div_cancel₀ _ (nz p i)]
    simp [clip,c]
  rw [e,a]

theorem need (h : State ρ) (p : UnitPhases D) (q : UnitPhases E)
    (a : Possible W ρ D E) : Conflict W ρ (E / D) := by
  obtain ⟨T,g,b,t,r⟩ := a
  by_contra c
  exact r.ne' (transfer h p q g b c t)

end ClockNetwork.SliceRead
