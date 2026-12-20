import Formal.ClockSliceReadColumns

/-!
A failed interpolation has a minimal support. On a minimally dependent set, a diagonal multiplier respects the restricted column space exactly when it is constant.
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


def Flat {α : Type} (g : Z → α) (S : Finset Z) :=
  ∀ i ∈ S, ∀ j ∈ S, g i = g j

theorem witness (h : Circuit ρ S) : ∃ v, Missing ρ S v := by
  obtain ⟨u,p⟩ := not_forall.mp h.dependent
  exact ⟨u,p,fun i a => h.deletions i a u⟩

theorem stationary (h : Circuit ρ S) (p : ExchangeRead.Stationary H ρ) : Flat H S := by
  intro i a j b
  by_contra c
  exact c (CircuitRead.level (colored h a b c) p i a j b)

theorem localize (h : ¬Reach ρ R v) :
    ∃ S ⊆ R, Circuit ρ S ∧ ¬Reach ρ S v := by
  let C := R.powerset.filter fun U => ¬Reach ρ U v
  obtain ⟨S,b,g⟩ := exists_min_image C card
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨r,p⟩ := mem_filter.mp b
  have a := mem_powerset.mp r
  have m : Missing ρ S v := by
    refine ⟨p,fun i e => ?_⟩
    by_contra n
    exact (card_erase_lt_of_mem e).not_ge (g (S.erase i)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans a),n⟩))
  exact ⟨S,a,⟨fun u => p (u v),fun _ e => erased m e⟩,p⟩

theorem obstruction {g : Z → ℂ} :
    (∃ v, ¬Reach ρ R (g * op ρ v)) ↔ ∃ S ⊆ R, Circuit ρ S ∧ ¬Flat g S := by
  constructor
  · rintro ⟨v,b⟩
    obtain ⟨S,a,c,m⟩ := localize b
    refine ⟨S,a,c,fun e => m ?_⟩
    by_cases h : S.Nonempty
    · obtain ⟨i,p⟩ := h
      exact ⟨g i • v,fun j q => by rw [map_smul,Pi.smul_apply,smul_eq_mul,
        Pi.mul_apply,e i p j q]⟩
    exact ⟨0,fun i p => (h ⟨i,p⟩).elim⟩
  rintro ⟨S,a,c,m⟩
  unfold Flat at m
  push Not at m
  obtain ⟨i,p,j,q,b⟩ := m
  obtain ⟨_,e⟩ := witness c
  obtain ⟨u,_,d⟩ := changed (g := g) e p q b
  exact ⟨u,fun ⟨w,r⟩ => d ⟨w,fun k l => r k (a l)⟩⟩

end ClockNetwork.SliceRead
