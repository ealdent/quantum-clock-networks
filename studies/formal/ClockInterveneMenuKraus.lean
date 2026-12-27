import Formal.ClockInterveneMenuAdaptive
import Formal.ClockInterveneOutcomes

/-! Complete families of Kraus operators are instruments in the adaptive theorem. Each term may have its own two energy changes and all future operations can depend on its reported outcome. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype A] [Fintype X]

def back (V : X → Table A) (E : Table A) : Table A :=
  fun a b => ∑ k, ∑ i, ∑ j, V k j b * conj (V k i a) * E i j

theorem back_pos (V : X → Table A) {E : Table A} (e : Positive E) : Positive (back V E) := by
  obtain ⟨D,d,v,p⟩ := e
  refine ⟨X × D,inferInstance,fun a t => ∑ i, conj (V t.1 i a) * v i t.2,?_⟩
  intro a b
  rw [back,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  simp only [p,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem back_weight (V : X → Table A) (R E : Table A) :
    weight (branch V R) E = weight R (back V E) := by
  let e : (A × A × A × A × X) ≃ (A × A × X × A × A) :=
    ⟨fun ⟨i,j,a,b,k⟩ => (a,b,k,j,i),fun ⟨a,b,k,j,i⟩ => (i,j,a,b,k),
     fun _ => rfl,fun _ => rfl⟩
  let u (p : A × A × A × A × X) :=
    V p.2.2.2.2 p.1 p.2.2.1 * conj (V p.2.2.2.2 p.2.1 p.2.2.2.1) *
      R p.2.2.1 p.2.2.2.1 * E p.2.1 p.1
  let v (p : A × A × X × A × A) :=
    R p.1 p.2.1 * (V p.2.2.1 p.2.2.2.2 p.1 * conj (V p.2.2.1 p.2.2.2.1 p.2.1) *
      E p.2.2.2.1 p.2.2.2.2)
  have t := Fintype.sum_equiv e u v (fun p => by simp only [u,v,e,Equiv.coe_fn_mk]; ring)
  simpa only [u,v,weight,branch,back,Fintype.sum_prod_type,sum_mul,mul_sum] using t

theorem back_sub (V : X → Table A) (E F : Table A) :
    back V (E-F) = back V E - back V F := by
  funext i j
  simp only [back,Pi.sub_apply,mul_sub,sum_sub_distrib]

variable [Fintype O]

def full (V : O → X → Table A) := (∑ o, back (V o) diagOne) = diagOne

theorem kraus (V : O → X → Table A) (c : full V) : instrument (fun o => branch (V o)) := by
  intro E e
  refine ⟨∑ o, back (V o) (E o),⟨Decision.add_all _ (fun o => back_pos _ (e o).yes),?_⟩,?_⟩
  · have h := Decision.add_all univ (fun o => back_pos (V o) (e o).no)
    simpa only [back_sub,sum_sub_distrib,show ∑ o, back (V o) diagOne = diagOne from c] using h
  intro R
  simp only [back_weight]
  simp only [weight,sum_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable [Fintype B]

/-- Different recorded outcomes, hidden Kraus terms and transcripts can all
have different energy changes. No record is conditioned away. -/
theorem physical_bound (H : A → ℝ) (K : B → ℝ) {R S : Table (A × B)}
    (r : State R) (s : State S)
    (V : List O → O → X → Table (A × B)) (c : ∀ pre, full (V pre))
    (h k : List O → O → X → ℝ)
    (p : ∀ pre o a x y, V pre o a x y ≠ 0 → H x.1 - H y.1 = h pre o a)
    (q : ∀ pre o a x y, V pre o a x y ≠ 0 → K x.2 - K y.2 = k pre o a)
    {E : List O → Table (A × B)} (e : ∀ pre, Binary (E pre))
    (z : ∀ pre, accessible H K (E pre)) (n : ℕ) :
    let f : Policy (A × B) O := fun pre o => branch (V pre o)
    |(run f E n [] R).re - (run f E n [] S).re| ≤
      Real.sqrt (Fintype.card (A × B) * discrepancy H K R S) :=
  adaptive r s (fun pre o => shifted _ _ _ (p pre o) (q pre o))
    (fun pre => kraus _ (c pre)) e z n

end Menu

end ClockNetwork.Intervene.Visibility
