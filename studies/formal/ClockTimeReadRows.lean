import Formal.ClockTimeReadLive

/-!
When different populated labels have different energies, the test simplifies. A schedule exists exactly when live product rows are dependent within some fixed-sum sector.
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


def Distinct (F : Z → ℝ) (ρ : Mat Z) :=
  ∀ i j, (∃ y, ρ i y ≠ 0) → (∃ y, ρ j y ≠ 0) → F i = F j → i = j

def group (F : Z → ℝ) (ρ : Mat Z) (I : Type) [Fintype I] (z : ℝ) :=
  univ.filter (fun x : I → Z => PhaseDrift.Live ρ x ∧ PhaseDrift.frequency F x = z)

theorem active (p : SliceRead.Flat (PhaseDrift.frequency F) A)
    (b : ∀ X ∈ A, PhaseDrift.Live ρ X)
    (u : ∀ X ∈ A, ∀ Y ∈ A, (∀ k, F (X k) = F (Y k)) → X = Y)
    (d : ¬Covers (plain ρ I) A) : Varies F ρ I := by
  obtain ⟨_,z⟩ := not_forall.mp d
  obtain ⟨S,q,c,_⟩ := SliceRead.localize z
  obtain ⟨X,x,Y,y,m⟩ := many c (fun i a => b i (q a))
  refine ⟨S,c,fun i a j e => p i (q a) j (q e),?_⟩
  by_contra! e
  exact m (u X (q x) Y (q y) fun k => e k X x Y y)

theorem failure (h : Varies F ρ I) : ∃ z, ¬Covers (plain ρ I) (group F ρ I z) := by
  obtain ⟨S,m,q,k,e⟩ := h
  obtain ⟨x,r⟩ : S.Nonempty := by
    by_contra b
    exact e fun i u => (b ⟨i,u⟩).elim
  refine ⟨PhaseDrift.frequency F x,fun c => m.dependent ?_⟩
  intro v
  obtain ⟨w,g⟩ := c v
  exact ⟨w,fun i a => g i (mem_filter.mpr
    ⟨mem_univ _,populated m e a,q i a x r⟩)⟩

theorem injective (p : Distinct F ρ) :
    Varies F ρ I ↔ ∃ z, ¬Covers (plain ρ I) (group F ρ I z) := by
  refine ⟨failure,?_⟩
  rintro ⟨z,u⟩
  have m (x) (b : x ∈ group F ρ I z) := (mem_filter.mp b).2
  exact active (fun x a y b => (m x a).2.trans (m y b).2.symm)
    (fun x a => (m x a).1)
    (fun x a y b e => funext fun k => p _ _ ((m x a).1 k) ((m y b).1 k) (e k)) u

end ClockNetwork.TimeRead
