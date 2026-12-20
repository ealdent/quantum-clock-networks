import Formal.ClockSpectralDirectionExact

/-!
Criteria for the common orientation of any finite family
of real finite-frequency signals, for an unknown common
origin ranging over the entire line.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}
open Onset
variable {label : I → J} {p : J → ℝ → ℝ} {t h : ℝ} {f : Bool}
variable {N : ℕ} {u : ℝ} {g : Bool}

theorem classification (r : Expansion label ω c p) (w : Enough label N)
    (q : Resolved label ω h) :
    (Grid p N h ↔ Witness ω c) ∧ (Whole p ↔ Witness ω c) ∧
    (Exact p N h ↔ ¬ Center ω c) ∧ (Symmetric p ↔ Center ω c) := by
  have s := sufficient r w q
  refine ⟨⟨fun b => necessary r b.whole,s⟩,⟨necessary r,fun x => (s x).whole⟩,
    ⟨fun b a => b.asymmetric (symmetric r a),exact_test r w q⟩,?_,symmetric r⟩
  intro x
  by_contra d
  exact (exact_test r w q d).asymmetric x

theorem short (r : Expansion label ω c p) (w : Enough label N)
    {W : ℝ} (e : 0 < W) :
    ∃ h : ℝ, 0 < h ∧ (∀ k : Fin N, k.val*h ∈ Set.Ico 0 W) ∧
      (Grid p N h ↔ Witness ω c) ∧ (Whole p ↔ Witness ω c) ∧
      (Exact p N h ↔ ¬ Center ω c) ∧ (Symmetric p ↔ Center ω c) := by
  obtain ⟨h,b,l,s⟩ := steps r N e
  exact ⟨h,b,s,classification r w l⟩

theorem enough (label : I → J) : Enough label (Fintype.card I) :=
  fun _ => card_le_univ _

theorem center_iff (r : Expansion label ω c p) :
    Symmetric p ↔ Center ω c := by
  obtain ⟨_,_,_,_,_,_,x⟩ := short r (enough label) one_pos
  exact x

theorem whole_iff (r : Expansion label ω c p) :
    Whole p ↔ Witness ω c := by
  obtain ⟨_,_,_,_,x,_⟩ := short r (enough label) one_pos
  exact x

end ClockNetwork.SpectralDirection
