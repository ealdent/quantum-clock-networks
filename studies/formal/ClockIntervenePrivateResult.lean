import Formal.ClockIntervenePrivatePinch

/-! One internal-control experiment, three different stationarity questions. The energy law, physical drive and local comparisons are held fixed across the independence test. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
open Pattern
variable {l k : ℕ} [NeZero m]

def record (m l : ℕ) [NeZero m] (a b : Bool) :=
  trial (Pattern.response m) (fun x => P x.1) (fun x => Q x.1) (Pattern.tick m)
    (prepare l a b (freshSource (Fin m)))

theorem transcript (l : ℕ) (a b : Bool) :
    record m l a b = included (proposed m) :=
  product P Q (Pattern.tick m) (Pattern.response m) (Pattern.target m) (Pattern.target m) l a b

theorem minimum_inside [NeZero l] (e : m ≤ l) (a b : Bool) (k : ℕ) :
    accounts P Q (Pattern.tick m) F (Pattern.response m) (record m l a b) k ↔ m ≤ k := by
  rw [transcript,equivalence,Pattern.minimum _ e]

theorem preloaded (m : ℕ) [NeZero m] :
    ∃ σ : Table (Four (Fin m)), State σ ∧ Invariant (sumLaw (P+Q) F) σ ∧
      ∀ (l : ℕ) (a b : Bool),
        trial (Pattern.response m) (fun x => P x.1) (fun x => Q x.1) (Pattern.tick m)
          (prepare l a b σ) = record m l a b := by
  have v : State (freshSource (Fin m)) := (fresh_valid).1
  obtain ⟨σ,s,h,t⟩ := simultaneous (sumLaw (P+Q) F) v
  exact ⟨σ,s,h,fun l a b => t l a b _ _ _ _ _ _ Pattern.fixed⟩

theorem variation (e : 2 ≤ m) (a b : Bool) :
    ∃ i : Fin m, record m m a b ((i,i),true,true) ≠
      record m m a b ((0,0),true,true) := by
  let i : Fin m := ⟨1,e⟩
  refine ⟨i,?_⟩
  rw [transcript,included,included,same_witness (by decide) e,mul_zero]
  exact ne_of_lt (mul_pos portion_pos (initial (m := m)))

theorem cannot_be_independent (e : 2 ≤ m) (a b : Bool)
    {S : Table (Question m × Four (Fin m))} {σ : Table (Four (Fin m))}
    (s : Fresh S σ) (h : Invariant (ignoreLabel (sumLaw (P+Q) F)) S)
    (u : trial (Pattern.response m) (fun x => P x.1) (fun x => Q x.1) (Pattern.tick m) S =
      record m m a b) : ¬ Independent σ := by
  intro k
  obtain ⟨i,p⟩ := variation e a b
  rw [← u] at p
  exact p (blind_product P Q (Pattern.tick m) (Pattern.response m) F s h k
    (same_difference.mpr (by simp)) _)
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
