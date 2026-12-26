import Formal.ClockInterveneEvidenceBell
import Formal.ClockInterveneFreshDichotomy
import Formal.ClockInterveneAuditEvent

/-! The comparison applies to full label and detector records with independent meter supply, the same settings, and the same final tests. Every event is included simultaneously. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
open Renew
variable {O : Type} [Fintype A] [Fintype B] [Fintype O]
variable {R S : Table A} {τ : Table B} {H K : A → ℝ} {F : B → ℝ}
variable {c : ℝ}

omit [Fintype A] in
theorem rotate (g : covers R S c) (u : A → ℂ) :
    covers (Pulse.kick u R) (Pulse.kick u S) c := by
  have h := diagonal_positive u g
  unfold covers
  convert h using 1
  funext i j
  simp [boost,Pulse.kick,mul_sub]
  ring

theorem pointwise [NeZero m] (h : covers R S c) (v : Invariant (H+K) S) (s : State τ)
    (D : Detector (A × B) O) (f : Bridge.conserving (sumLaw (H+K) F) D) (t : ℝ)
    {M N : Table (Question m × A × B)}
    (a : right M = tensor R τ) (b : right N = tensor S (cut F τ))
    (q : Question m) (o : O) :
    play D (fun x => H x.1) (fun x => K x.1) t M (q,o) ≤
      c * play D (fun x => H x.1) (fun x => K x.1) t N (q,o) := by
  rw [equivalent _ _ _ _ M false false,equivalent _ _ _ _ N false false,
    a,b,Internal.product,Internal.product,included,included,mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ portion_pos.le
  have r : Invariant (H+K) (drive H K t q S) :=
    fun i j ne => by rw [driven,v i j ne,mul_zero]
  exact separate r (rotate h _) s (D.pos o) (f o)

theorem subset [NeZero m] (h : covers R S c) (v : Invariant (H+K) S) (s : State τ)
    (D : Detector (A × B) O) (f : Bridge.conserving (sumLaw (H+K) F) D) (t : ℝ)
    {M N : Table (Question m × A × B)}
    (a : right M = tensor R τ) (b : right N = tensor S (cut F τ))
    (W : Finset (Question m × O)) :
    ∑ z ∈ W, play D (fun x => H x.1) (fun x => K x.1) t M z ≤
      c * ∑ z ∈ W, play D (fun x => H x.1) (fun x => K x.1) t N z := by
  rw [mul_sum]
  exact sum_le_sum fun z _ => pointwise h v s D f t a b z.1 z.2

open Bridge

theorem bell_trials (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] {τ : Table B} (s : State τ) (F : B → ℝ) :
    let H := energySum X (Bridge.west bellLaw)
    let K := energySum X (Bridge.east bellLaw)
    ∃ S, State S ∧ Invariant (H+K) S ∧
      State (cut F τ) ∧ Invariant F (cut F τ) ∧ Independent (tensor S (cut F τ)) ∧
      ∀ (m : ℕ) [NeZero m] (O : Type) [Fintype O] (D : Detector ((X → Pair) × B) O),
        Bridge.conserving (sumLaw (H+K) F) D →
      ∀ (t : ℝ) (M : Table (Question m × (X → Pair) × B)),
        right M = tensor (series X bell) τ →
      ∀ W : Finset (Question m × O),
      ∑ z ∈ W, play D (fun x => H x.1) (fun x => K x.1) t M z ≤
        4 * Real.sqrt (Fintype.card X) * ∑ z ∈ W, play D (fun x => H x.1)
          (fun x => K x.1) t (prepare m true true (tensor S (cut F τ))) z := by
  obtain ⟨S,d,v,h⟩ := bell_bound X
  refine ⟨S,d,v,cut_state _ s,Sector.fixed _ _,prepared d (cut_state _ s),?_⟩
  intro m _ O _ D f t M a W
  exact subset h v s D f t a (reduction (fresh _ _ _ _)) W
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
