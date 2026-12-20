import Formal.ClockTimeReadRows

/-!
Pad an injection of slots with one occupied letter. All padded tuples acquire the same extra energy. Each restricted product column differs from an old column by a tail factor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TimeRead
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
variable {k l : I} {X Y : I → Z} {U : Bool → Operator (I → Z)}
variable {K : (Z → ℂ) → Prop} {A : Finset (I → Z)}

attribute [-instance] Fintype.decidablePiFintype

variable {e : I ↪ J} {Y₀ : J → Z}


def pad (e : I ↪ J) (i : Z) (X : I → Z) : J → Z :=
  Function.extend e X (fun _ => i)

def tail (e : I ↪ J) := univ \ univ.map e

omit [Fintype I] [Fintype J] [Fintype Z] in
theorem original (e : I ↪ J) (i : Z) (X : I → Z) (k : I) :
    pad e i X (e k) = X k := e.injective.extend_apply ..

omit [Fintype Z] in
theorem extra (i : Z) (X : I → Z) {j : J} (b : j ∈ tail e) :
    pad e i X j = i := by
  have h : ¬ ∃ k, e k = j := fun ⟨k,m⟩ =>
    (mem_sdiff.mp b).2 (mem_map.mpr ⟨k,mem_univ _,m⟩)
  simp [pad,Function.extend,h]

omit [Fintype Z] in
theorem energy (e : I ↪ J) (F : Z → ℝ) (i : Z) (X : I → Z) :
    PhaseDrift.frequency F (pad e i X) =
      (∑ _ ∈ tail e, F i) + PhaseDrift.frequency F X := by
  rw [PhaseDrift.frequency,← sum_sdiff (subset_univ (univ.map e)),sum_map]
  simp only [original,PhaseDrift.frequency]
  exact congrArg (· + _) (sum_congr rfl fun j u => congrArg F (extra i X u))

def scale (e : I ↪ J) (i : Z) (ρ : Mat Z) (Y : J → Z) :=
  ∏ j ∈ tail e, ρ i (Y j)

omit [Fintype Z] in
theorem entry (e : I ↪ J) (i : Z) (ρ : Mat Z) (X : I → Z) (Y : J → Z) :
    plain ρ J (pad e i X) Y = scale e i ρ Y * plain ρ I X (Y ∘ e) := by
  rw [Batch.plain,← prod_sdiff (subset_univ (univ.map e)),prod_map]
  simp only [original,Batch.plain,Function.comp_apply]
  exact congrArg (· * _) (prod_congr rfl fun j u => by rw [extra i X u])

end ClockNetwork.TimeRead
