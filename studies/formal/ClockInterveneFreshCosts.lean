import Formal.ClockInterveneFreshPlay

/-! Every run is scored. A competitor may supply and correlate both command registers. Exactly the same meter delivery and comparisons are used as with independent outside choices. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable [Fintype A] [Fintype B] [Fintype O]
variable (P Q : A → ℝ) (t : ℝ) (F : B → ℝ) (T : Detector (A × B) O)

def simulation (p : Question m × O → ℝ) (k : ℕ) :=
  ∃ (X Z D : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype D)
    (E G : X → ℝ) (R : Z → ℝ) (s : Table (Question m × A × X × Z))
    (V : Send (X × Z) B D) (L : D → ℝ),
      Fintype.card Z ≤ k ∧ State s ∧
      Invariant (ignoreLabel (sumLaw (P + Q) (sumLaw (E + G) R))) s ∧
      Conserves (sumLaw (E + G) R) F L V ∧
      ∃ v : Isometry V, play (earlier T v)
        (fun i => P i.1 + E i.2.1) (fun i => Q i.1 + G i.2.1) t s = p

theorem full_cost [NeZero m] (p : Question m → O → ℝ) (k : ℕ) :
    simulation P Q t F T (included p) k ↔ fits P Q t F T p k := by
  constructor
  · rintro ⟨X,Z,D,a,b,c,E,G,R,s,V,L,u,y,h,w,v,e⟩
    rw [← equivalence]
    exact ⟨X,Z,D,a,b,c,E,G,R,run (pair m) s,right s,V,L,u,state y (physical (settles m)),
      fresh_commands (settles m) _,stationary (H := sumLaw (P+Q) (sumLaw (E+G) R)) h _,w,v,e⟩
  rintro ⟨X,Z,D,a,b,c,E,G,R,ρ,V,L,u,y,h,v,w,e⟩
  refine ⟨X,Z,D,a,b,c,E,G,R,prepare m false false ρ,V,L,u,(prepared_state _ _ y).1,
    include_coins _ _ _ h,w,v,?_⟩
  rw [initial,channel P Q t T E G (fresh _ _ _ _) v,funext e]

open Pattern Correlation
variable {l : ℕ}

theorem size_law [NeZero m] [NeZero l] (a : m ≤ l) (k : ℕ)
    (S : Table (Question l × Device m)) (h : right S = freshSource (Fin m)) :
    simulation Pattern.P Pattern.Q (Pattern.tick m) Pattern.F (Pattern.response m)
      (play (Pattern.response m) (fun x => Pattern.P x.1) (fun x => Pattern.Q x.1)
        (Pattern.tick m) S) k ↔ m ≤ k := by
  rw [equivalent _ _ _ _ S false false,h]
  change simulation _ _ _ _ _ (record m l false false) k ↔ _
  rw [transcript,full_cost,minimum _ a]

theorem opposing [NeZero m] (q : Question (2*m)) (t : ℝ) :
    play (Pattern.response m) H K t (conditioned m (2*m)) (q,true,true) =
    portion (2*m) * ((m:ℝ)⁻¹)^3 := by
  rw [formula,same_source,Filter.base_fixed,Filter.reference]

theorem counts :
    let T := Pattern.response 3
    let S := play T (fun x => Pattern.P x.1) (fun x => Pattern.Q x.1) (Pattern.tick 3)
      (prepare 6 false false (freshSource (Fin 3)))
    let W := play T H K (Pattern.tick 3) (conditioned 3 6)
    S ((0,0),true,true) = 3/972 ∧ S ((1,1),true,true) = 0 ∧
    ∀ q : Question 6, W (q,true,true) = 1/972 := by
  dsimp only
  rw [initial]
  change record 3 6 false false _ = _ ∧ record 3 6 false false _ = _ ∧ _
  rw [transcript,included,included,on_diagonal,on_diagonal]
  refine ⟨by norm_num [portion_eq],by norm_num,fun q => ?_⟩
  rw [opposing]
  norm_num [portion_eq]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
