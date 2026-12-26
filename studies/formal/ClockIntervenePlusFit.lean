import Formal.ClockIntervenePlusLaw
import Formal.ClockIntervenePrivateSix

/-! No freshness premise on the initial state. Reproducing every inspected record costs the same hidden dimension as reproducing the full external answer table. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
open Bridge
variable [Fintype A] [Fintype B] [Fintype O]
variable (P Q : A → ℝ) (t : ℝ) (F : B → ℝ) (T : Detector (A × B) O)

/-- Arbitrary correlations with both setting registers allowed.
Failure of either check stays in the output space. -/
def simulation (p : Option (Question m × O) → ℝ) (k : ℕ) :=
  ∃ (X Z D : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype D)
    (E G : X → ℝ) (R : Z → ℝ) (s : Table (Question m × A × X × Z))
    (V : Send (X × Z) B D) (L : D → ℝ),
      Fintype.card Z ≤ k ∧ State s ∧
      Invariant (ignoreLabel (sumLaw (P + Q) (sumLaw (E + G) R))) s ∧
      Conserves (sumLaw (E + G) R) F L V ∧
      ∃ v : Isometry V, result (earlier T v)
        (fun i => P i.1 + E i.2.1) (fun i => Q i.1 + G i.2.1) t s = p

theorem cost [NeZero m] (p : Question m → O → ℝ) (k : ℕ) :
    simulation P Q t F T (withFailure 1 (included p)) k ↔ fits P Q t F T p k := by
  constructor
  · rintro ⟨X,Z,D,a,b,c,E,G,R,s,V,L,u,y,h,w,v,e⟩
    obtain ⟨σ,i,j,g⟩ := decompose (earlier T v)
      (fun i => P i.1 + E i.2.1) (fun i => Q i.1 + G i.2.1) t y
    rw [g] at e
    have one : rate s = 1 := by
      have z := congrFun e none
      simp only [withFailure] at z
      linarith
    rw [← equivalence]
    refine ⟨X,Z,D,a,b,c,E,G,R,prepare m false false σ,σ,V,L,u,(prepared_state _ _ i).1,
      fresh _ _ _ _,include_coins _ _ _ (j _ h),w,v,?_⟩
    funext z
    simpa only [withFailure,one,one_mul] using congrFun e (some z)
  rintro ⟨X,Z,D,a,b,c,E,G,R,ρ,V,L,u,y,h,v,w,e⟩
  refine ⟨X,Z,D,a,b,c,E,G,R,prepare m false false ρ,V,L,u,(prepared_state _ _ y).1,
    include_coins _ _ _ h,w,v,?_⟩
  rw [ideal _ _ _ _ y,channel P Q t T E G (fresh _ _ _ _) v,funext e]

open Pattern Correlation
variable {l : ℕ}

theorem exact_size [NeZero m] [NeZero l] (a : m ≤ l) (k : ℕ) :
    simulation Pattern.P Pattern.Q (Pattern.tick m) Pattern.F (Pattern.response m)
      (result (Pattern.response m) (fun x => Pattern.P x.1) (fun x => Pattern.Q x.1)
        (Pattern.tick m) (prepare l false false (freshSource (Fin m)))) k ↔ m ≤ k := by
  rw [ideal _ _ _ _ fresh_valid.1]
  change simulation _ _ _ _ _ (withFailure 1 (record m l false false)) k ↔ _
  rw [transcript,cost,minimum _ a]

omit [Fintype A] in
theorem classical_output (f : Question l → Table A) (a b : A) :
    reduced (Correlation.scheduled f) a b = (portion l:ℂ) * right (Correlation.scheduled f) a b := by
  simp [reduced,Correlation.scheduled,portion,right]

theorem classical_rate {f : Question l → Table A} (s : State (Correlation.scheduled f)) :
    rate (Correlation.scheduled f) = portion l := by
  rw [rate,total]
  simp only [classical_output,← mul_sum]
  rw [show ∑ i, right (Correlation.scheduled f) i i = 1 from (right_state s).one,mul_one,ofReal_re]

theorem six_inputs [NeZero m] :
    rate (conditioned m (2*m)) = ((2:ℝ)*m)⁻¹ ^ 2 ∧
    ∀ x y, applyBoth (conditioned m (2*m)) x y =
      (portion (2*m):ℂ) * prepare (2*m) false false (base m) x y := by
  constructor
  · rw [conditioned,classical_rate actual.1,portion_eq]
    push_cast
    ring
  intro x y
  rw [two_tests,kept,prepare,coherent]
  have h (i j : Correlation.Device m) :
      reduced (conditioned m (2*m)) i j = (portion (2*m):ℂ) * base m i j := by
    have a := classical_output (setup m (l := 2*m)) i j
    change reduced (conditioned m (2*m)) i j = (portion (2*m):ℂ) * right (conditioned m (2*m)) i j at a
    rwa [same_source] at a
  simp only [tensor,withProgram,h]
  ring

theorem three : rate (conditioned 3 6) = 1/36 := by
  have a := (six_inputs (m := 3)).1
  norm_num at a ⊢
  exact a

end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
