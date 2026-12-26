import Formal.ClockIntervenePrivateSchedule

/-! A source on the same clocks and meter links, with no hidden system. Any conserved joint readout can be reproduced if command independence is weakened to uniform marginal probabilities. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Correlation
open Pattern
variable {l : ℕ}
abbrev Device (m : ℕ) := Four (Fin m)

def L (x : Device m) := sumLaw (P+Q) F x
def H (x : Device m) := P x.1 - P x.2
def K (x : Device m) := Q x.1 - Q x.2
def reading (m : ℕ) (q : Question l) :=
  drive (fun x : Device m => P x.1) (fun x => Q x.1)
    (Pattern.tick m) q (freshSource (Fin m))
def setup (m : ℕ) (q : Question l) := cut L (reading m q)

theorem additive (x : Device m) : L x = H x + K x := by
  simp only [L,H,K,sumLaw,F,Pi.add_apply,Pi.neg_apply]
  ring

theorem prepared_each [NeZero m] (q : Question l) :
    State (setup m q) := cut_state _ (valid_drive fresh_valid.1 _ _ _ _)

def repeated (x : Device m) := x.1.1 = x.1.2 ∧ x.2.1 = x.2.2

theorem supported (q : Question l) {x y : Device m} (h : setup m q x y ≠ 0) :
    L x = L y ∧ repeated x ∧ repeated y := by
  by_contra z
  contrapose! h
  simp only [setup,cut,reading,driven,freshSource,tensor,withProgram,outer,wavePair]
  unfold repeated at z
  split_ifs <;> simp_all

theorem neutral {x : Device m} (e : repeated x) :
    H x = K x ∧ L x = 2 * H x := by
  have k : H x = K x := by simp [H,K,P,Q,e.1,e.2]
  rw [additive,k]
  constructor
  · rfl
  ring

/-- The two meter links are the meters themselves, with identity
delivery. Each local turn now includes its link. -/
theorem untouched {m' : ℕ} (q : Question l) (u : Question m') (t : ℝ) :
    drive H K t u (setup m q) = setup m q := by
  funext x y
  rw [driven]
  by_cases h : setup m q x y = 0
  · rw [h,mul_zero]
  obtain ⟨a,b,c⟩ := supported q h
  obtain ⟨r,s⟩ := neutral b
  obtain ⟨v,w⟩ := neutral c
  have g : H x = H y := by linarith
  simp [phase,← r,← v,g,Pulse.wave]

theorem imitation [Fintype O] (D : Detector (Device m) O)
    (h : Bridge.conserving L D) (l : ℕ) (t : ℝ) :
    trial D H K t (scheduled (setup m (l := l))) =
      included (fun q => D.output (reading m q)) := by
  rw [joint]
  congr 1
  funext q o
  rw [untouched,Detector.output,Detector.output,setup,invariant_read (h o)]

theorem copies_all [NeZero m] (l : ℕ) (a b : Bool) :
    trial (Pattern.response m) H K (Pattern.tick m) (scheduled (setup m (l := l))) =
      record m l a b := by
  rw [imitation _ Pattern.fixed]
  funext ⟨q,o⟩
  rw [record,law _ _ _ _ (fresh _ _ _ _)]
  rfl
end Correlation
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
