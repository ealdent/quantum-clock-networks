import Formal.ClockInterveneTransport

/-! Move an arbitrary joint measurement on clocks and delivered meters back to their inputs, with the environment traced out. An isometry gives a complete measurement. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {O : Type} [Fintype B] [Fintype D]

def adjoint (V : Send M B D) (F : Table (A × B)) : Table (A × M) :=
  fun i j => ∑ u, ∑ b, ∑ c, V j.2 c u * conj (V i.2 b u) * F (i.1,b) (j.1,c)

theorem adjoint_pos (V : Send M B D) {F : Table (A × B)} (h : Positive F) :
    Positive (adjoint V F) := by
  obtain ⟨I,i,v,s⟩ := h
  refine ⟨D × I,inferInstance,fun x y => ∑ b, conj (V x.2 b y.1) * v (x.1,b) y.2,?_⟩
  intro x y
  rw [adjoint,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  simp only [s,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    enter [2,b]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem complete_adjoint [Fintype O] (T : Detector (A × B) O) {V : Send M B D}
    (h : Isometry V) : ∑ o, adjoint V (T.E o) = diagOne := by
  funext i j
  simp only [sum_apply,adjoint]
  rw [sum_comm]
  conv_lhs =>
    enter [2,d]
    rw [sum_comm]
    enter [2,b]
    rw [sum_comm]
  simp only [← mul_sum,complete]
  rw [sum_comm]
  have e : ∀ b c : B, diagOne (i.1,b) (j.1,c) = diagOne i.1 j.1 * diagOne b c := by
    intro b c
    simp [diagOne,ite_and]
    split_ifs <;> simp_all
  simp only [e]
  by_cases d : i.1 = j.1
  · simp only [d,show diagOne j.1 j.1 = 1 by simp [diagOne],one_mul]
    have z (v : D) (b : B) :
        ∑ c, V j.2 c v * conj (V i.2 b v) * diagOne b c = V j.2 b v * conj (V i.2 b v) := by
      simp [diagOne]
    simp only [z,h j.2 i.2]
    simp [diagOne,Prod.ext_iff,d,eq_comm]
  simp [diagOne,d,Prod.ext_iff]

def earlier [Fintype O] (T : Detector (A × B) O) {V : Send M B D} (h : Isometry V) :
    Detector (A × M) O where
  E o := adjoint V (T.E o)
  pos o := adjoint_pos _ (T.pos o)
  full := complete_adjoint T h

theorem dual [Fintype A] [Fintype M] (r : Table (A × M)) (V : Send M B D)
    (F : Table (A × B)) : weight r (adjoint V F) = weight (emit r V) F := by
  let e : ((A × M) × (A × M) × D × B × B) ≃ ((A × B) × (A × B) × M × M × D) :=
    ⟨fun ⟨⟨x,i⟩,⟨y,j⟩,d,b,c⟩ => ((x,c),(y,b),i,j,d),
     fun ⟨⟨x,c⟩,⟨y,b⟩,i,j,d⟩ => ((x,i),(y,j),d,b,c),fun _ => rfl,fun _ => rfl⟩
  let g (z : (A × M) × (A × M) × D × B × B) :=
    r z.1 z.2.1 * (V z.1.2 z.2.2.2.2 z.2.2.1 * conj (V z.2.1.2 z.2.2.2.1 z.2.2.1) *
      F (z.2.1.1,z.2.2.2.1) (z.1.1,z.2.2.2.2))
  let f (z : (A × B) × (A × B) × M × M × D) :=
    r (z.1.1,z.2.2.1) (z.2.1.1,z.2.2.2.1) * (V z.2.2.1 z.1.2 z.2.2.2.2 *
      conj (V z.2.2.2.1 z.2.1.2 z.2.2.2.2)) * F z.2.1 z.1
  have h := Fintype.sum_equiv e g f (fun i => by simp only [g,f,e,Equiv.coe_fn_mk,mul_assoc])
  simpa only [g,f,weight,adjoint,emit,Fintype.sum_prod_type,sum_mul,mul_sum] using h

end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
