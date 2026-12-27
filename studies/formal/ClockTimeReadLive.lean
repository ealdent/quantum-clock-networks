import Formal.ClockTimeReadSlot

/-!
Ignore absent product labels. A nonzero row always admits interpolation at a single site. Thus a dependent set of live rows needs several sites.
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


omit [Fintype Z] in
theorem live : PhaseDrift.Live ρ X ↔ ∃ Y, plain ρ I X Y ≠ 0 := by
  constructor
  · intro b
    choose Y p using b
    exact ⟨Y,prod_ne_zero_iff.mpr fun k _ => p k⟩
  rintro ⟨Y,b⟩ k
  exact ⟨Y k,fun g => b (prod_eq_zero (mem_univ k) g)⟩

theorem scalar {x : Z} (p : ∃ y, ρ x y ≠ 0) (v : Z → ℂ) :
    ∃ w, op ρ w x = v x := by
  obtain ⟨y,b⟩ := p
  refine ⟨(v x / ρ x y) • Meter.ket y,?_⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul,BinarySign.apply]
  simp [Meter.ket,div_mul_cancel₀ _ b]

theorem many (m : Circuit (plain ρ I) A) (b : ∀ X ∈ A, PhaseDrift.Live ρ X) :
    ∃ X ∈ A, ∃ Y ∈ A, X ≠ Y := by
  by_contra! g
  apply m.dependent
  intro v
  by_cases a : A.Nonempty
  · obtain ⟨X,u⟩ := a
    obtain ⟨w,e⟩ := scalar (live.mp (b X u)) v
    exact ⟨w,fun Y p => by rw [g Y p X u,e]⟩
  exact ⟨0,fun x h => (a ⟨x,h⟩).elim⟩

attribute [-instance] Fintype.decidablePiFintype

theorem populated (m : Circuit (plain ρ I) A)
    (b : ¬SliceRead.Flat (fun x => F (x k)) A) (u : X ∈ A) :
    PhaseDrift.Live ρ X := by
  have t : ∃ Y ∈ A, X ≠ Y := by
    by_contra! r
    exact b fun i p j q => by rw [← r i p,← r j q]
  obtain ⟨Y,p,r⟩ := t
  obtain ⟨w,g⟩ := m.deletions Y p 1
  rw [live]
  by_contra! e
  have c := g X (mem_erase.mpr ⟨r,u⟩)
  simp [BinarySign.apply,e] at c

end ClockNetwork.TimeRead
