import Formal.ClockInterveneFreshUniform

/-! A product pair of uniform superpositions in the memory sockets neutralizes both reversible writers. The recorded positions still look completely random. -/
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
theorem constant_entry (i j : Question m) :
    commands m false false i j = (portion m:ℂ) := by
  simp [commands,tensor,withProgram,coin,outer,norm_amp,portion_eq]

theorem ineffective [NeZero m] (R : Table (Question m × A)) :
    circuit (writer (joined m)) (prepare m false false R) = prepare m false false R := by
  funext ⟨k,q,x⟩ ⟨l,w,y⟩
  rw [matrix]
  simp only [prepare,tensor,withProgram,constant_entry]
  let W := writer (joined m)
  have h (i q k : Question m) : ∑ b, W (b,i) (k,q) = diagOne i q :=
    transparent (joint_basis m) i q k
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ b, ∑ j, (portion m:ℂ) * R (i,x) (j,y) *
        (W (b,i) (k,q) * conj (diagOne j w)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum,← mul_sum,← map_sum,← h j w l]
    _ = _ := by
      simp [diagOne,apply_ite (starRingEnd ℂ),mul_ite,← mul_sum,h]

theorem added (R : Table A) (l r : Bool) (k : Question m) :
    block (prepare m l r R) k = fun x y => (portion m:ℂ) * R x y := by
  funext x y
  exact fresh _ _ _ _ k x y

theorem looks_uniform [Fintype A] [Fintype O] (T : Detector A O) (H K : A → ℝ) (t : ℝ)
    (R : Table (Question m × A)) (l r : Bool) (k : Question m) (z : Question m × O) :
    record T H K t (prepare m l r R) (k,z) = portion m * trial T H K t R z := by
  rw [early,added,scaled]

theorem prearranged [NeZero m] (e : 2 ≤ m) :
    ∃ S : Table (Question (2*m) × Correlation.Whole m), State S ∧
      Invariant (fun z => Correlation.L z.2.2) S ∧ Independent S ∧
      circuit (writer (joined (2*m))) S = S ∧
      ∀ (a b : Bool) (k : Question (2*m)) z,
      record (Pattern.response m) Correlation.H Correlation.K (Pattern.tick m) S (k,z) =
        portion (2*m) * Internal.record m (2*m) a b z := by
  obtain ⟨R,s,h,_,_,_,_,_,z⟩ := Correlation.six m e
  refine ⟨prepare _ false false R,(prepared_state _ _ s).1,?_,(prepared_state _ _ s).2,
    ineffective _,?_⟩
  · have g : Invariant (ignoreLabel Correlation.L) R := by
      intro x y n
      apply h x y
      simpa only [ignoreLabel,← Correlation.additive] using n
    exact include_coins _ _ _ g
  intro a b k v
  rw [looks_uniform,z a b]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
