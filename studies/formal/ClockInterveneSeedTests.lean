import Formal.ClockInterveneSeedRank
import Formal.ClockInterveneFreshUniform

/-! A common draw reproduces the full conditional control experiment on preloaded meters. Too few values leave a locally measurable discrepancy for each finite set of visible signed gaps. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
open Renew
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype J]

def sameRecords (L : A → ℝ) (S R : Table A) :=
  ∀ (s : ℕ) (_ : NeZero s) (b : Question s) (H K : A → ℝ) (t : ℝ)
    (O : Type) (_ : Fintype O) (T : Detector A O), Bridge.conserving L T →
    Renew.record T H K t (written b (prepare s true true S)) =
      Renew.record T H K t (written b (prepare s true true R))

theorem records (L : A → ℝ) (R : Table A) : sameRecords L (cut L R) R := by
  intro s _ b H K t O _ T d
  funext ⟨k,z⟩
  rw [clean_records,clean_records,substitute L H K t T R _ _ _ d]

theorem any_pair (H : A → ℝ) (F : B → ℝ) {ρ : Table A} {τ : Table B}
    (r : State ρ) (s : State τ) :
    ∃ S : Table (A × B), State S ∧ Invariant (sumLaw H F) S ∧
      costAtMost S (2^(gaps (sumLaw H F)).card) ∧
      sameRecords (sumLaw H F) S (tensor ρ τ) := by
  obtain ⟨I,i,t,c,h⟩ := common H F
  exact ⟨_,cut_state _ (tensor_state r s),Sector.fixed _ _,
    ⟨I,i,_,_,_,c.le,h _ _ r s⟩,records _ _⟩

theorem detected (L : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}
    (r : State ρ) (s : State τ) {S : Table ((A × B) × C × D)} {k : ℕ}
    (v : State S) (w : Invariant (sumLaw L.clocks L.meters) S) (c : costAtMost S k)
    (x y : J → Lab A B C D) (a : Function.Injective (fun j => jump L.clocks (order (x j)) (order (y j))))
    (n : ∀ j, L.transition ρ τ (x j) (y j)) (e : k < Fintype.card J + 1) :
    ∃ (j : J), ∃ U V, Available L.firstSite U ∧ Available L.secondSite V ∧
      ‖arrange (tensor ρ τ) (x j) (y j)‖ ≤
        agree (arrange (tensor ρ τ)) U V - agree (arrange S) U V := by
  obtain ⟨j,z⟩ := plus_diagonal v w c (order ∘ x) (order ∘ y) a
    (fun i => sub_ne_zero.mpr (n i).2.1) e
  have f : arrange S (x j) (y j) = 0 := z
  obtain ⟨⟨b,d⟩,ne,h,g⟩ := n j
  have q : x j ≠ y j := fun r => ne (by rw [r])
  have p : arrange (tensor ρ τ) (x j) (y j) ≠ arrange S (x j) (y j) := by
    rw [f]
    exact mul_ne_zero h g
  obtain ⟨U,V,o,l,t⟩ := entry_detected (arrange_state (tensor_state r s)) (arrange_state v) q b d p
  exact ⟨j,U,V,o,l,by simpa only [f,sub_zero] using t⟩
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
