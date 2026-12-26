import Formal.ClockIntervenePrivateFit

/-! A single stationary replacement agrees with the entire internal record for every diagonal drive and every conserving response. Requiring the unturned meters to be independent can forbid that replacement. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
variable [Fintype A] [Fintype B] [Fintype O]
variable (L H K : A → ℝ) (t : ℝ) (T : Detector A O)

/-- No extra dimension or change to the controls is needed. -/
theorem substitute (ρ : Table A) (m : ℕ) (l r : Bool)
    (s : Bridge.conserving L T) :
    trial T H K t (prepare m l r (cut L ρ)) = trial T H K t (prepare m l r ρ) := by
  funext ⟨q,o⟩
  rw [law T H K t (fresh _ _ _ _),law T H K t (fresh _ _ _ _)]
  have e : drive H K t q (cut L ρ) = cut L (drive H K t q ρ) := by
    funext i j
    simp only [driven,cut,mul_ite,mul_zero]
  rw [e,Detector.output,Detector.output,invariant_read (s o)]

theorem simultaneous {ρ : Table A} (a : State ρ) :
    ∃ σ : Table A, State σ ∧ Invariant L σ ∧
      ∀ (m : ℕ) (l r : Bool) (H K : A → ℝ) (t : ℝ)
        (O : Type) (_ : Fintype O) (T : Detector A O), Bridge.conserving L T →
        trial T H K t (prepare m l r σ) = trial T H K t (prepare m l r ρ) :=
  ⟨cut L ρ,cut_state _ a,Sector.fixed _ _,fun m l r H K t _ _ T =>
    substitute L H K t T ρ m l r⟩

theorem product (D : Detector (A × B) O) (ρ : Table A) (τ : Table B)
    (m : ℕ) (l r : Bool) :
    trial D (fun x => H x.1) (fun x => K x.1) t (prepare m l r (tensor ρ τ)) =
      included (Bridge.law H K D ρ τ t) := by
  funext ⟨q,o⟩
  rw [law _ _ _ _ (fresh _ _ _ _)]
  change portion m * D.output
    (Pulse.operate (Pulse.wave ∘ phase H K t q) (tensor ρ τ)) o = _
  rw [Pulse.on_product]
  rfl

/-- An unturned meter can have arbitrary energy and dimension.
It cannot help if completely uncorrelated with the driven system. -/
theorem blind_product [NeZero m] (D : Detector (A × B) O) (F : B → ℝ)
    {S : Table (Question m × A × B)} {ρ : Table (A × B)} (f : Fresh S ρ)
    (a : Invariant (ignoreLabel (sumLaw (H+K) F)) S) (b : Independent ρ)
    {q w : Question m} (e : difference q = difference w) (o : O) :
    trial D (fun x => H x.1) (fun x => K x.1) t S (q,o) =
    trial D (fun x => H x.1) (fun x => K x.1) t S (w,o) := by
  have h := left_fixed (source_fixed f a)
  have r : Invariant (fun x : A × B => H x.1 + K x.1) ρ := by
    intro i j n
    rw [← b]
    simp only [PairTest.separate,tensor,withProgram,h i.1 j.1 n,zero_mul]
  rw [law _ _ _ _ f,law _ _ _ _ f,blind _ _ t e r]
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
