import EinsteinCollinearCutoff

/-! # Regrouping the spatial cubic on finite packets of tensor modes -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

open HJ.Flow.DeSitter.Torus
open TensorForm (Ray forward_ne Forward)

/-- Even the ordered term obeys the catalog selection rule. -/
theorem ordered_covered (e : Catalog) (x y z : Site) {A B C : Tensor ℝ} {a b c : ℝ}
    (ha : TT x.1.val A) (hb : TT y.1.val B) (hc : TT z.1.val C)
    (hv : ordered (tensor x.1.val A a) (tensor y.1.val B b) (tensor z.1.val C c) ≠ 0) :
    ∃! g : Ordered e, g.val.support = {x,y,z} := by
  have rel : Related x.1.val y.1.val z.1.val :=
    by_contra fun n => hv (ordered_off n A B C a b c)
  have n {v : Vec ℝ} (hx : Along v x.1.val) (hy : Along v y.1.val) (hz : Along v z.1.val) :
      False := hv (ordered_zero hx hy hz (forward_ne x.1.property) (forward_ne y.1.property)
        (forward_ne z.1.property) ha hb hc a b c)
  apply cover e _ _ _ rel
  · intro h
    have t : Along (direction x.1.val) y.1.val := by rw [h]; exact Along.refl _
    exact n (Along.refl _) t (rel.along (Along.refl _) t)
  · intro h
    have t : Along (direction x.1.val) z.1.val := by rw [h]; exact Along.refl _
    exact n (Along.refl _) (rel.swap.along (Along.refl _) t) t
  · intro h
    have t : Along (direction y.1.val) z.1.val := by rw [h]; exact Along.refl _
    exact n (rel.cycle.along (Along.refl _) t) (Along.refl _) t

theorem ordered_sum₁ {J : Type} (s : Finset J) (F : J → Tensor R) (B C : Tensor R) :
    ordered (∑ j ∈ s, F j) B C = ∑ j ∈ s, ordered (F j) B C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordered_smul 0 1 1 (0:Tensor R) B C
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,ordered_add₁,ih]

theorem ordered_sum₂ {J : Type} (s : Finset J) (F : J → Tensor R) (A C : Tensor R) :
    ordered A (∑ j ∈ s, F j) C = ∑ j ∈ s, ordered A (F j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordered_smul 1 0 1 A (0:Tensor R) C
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,ordered_add₂,ih]

theorem ordered_sum₃ {J : Type} (s : Finset J) (F : J → Tensor R) (A B : Tensor R) :
    ordered A B (∑ j ∈ s, F j) = ∑ j ∈ s, ordered A B (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordered_smul 1 1 0 A B (0:Tensor R)
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,ordered_add₃,ih]

theorem cubic_covered (e : Catalog) (s : Finset Site) (F : Site → Tensor R)
    (hf : ∀ x y z, ordered (F x) (F y) (F z) ≠ 0 →
        ∃ g : Ordered e, g.val.support = {x,y,z}) :
    cubic (∑ x ∈ s, F x) =
      ∑ g ∈ cutoff e s, vertex (F g.val.a) (F g.val.b) (F g.val.d) := by
  have h := regroup e s (fun p => ordered (F p.1) (F p.2.1) (F p.2.2)) (fun _ => hf _ _ _)
  simp only [sum_product,sum_six] at h
  rw [cubic,ordered_sum₁]
  simp only [ordered_sum₂]
  simp only [ordered_sum₃]
  exact h

theorem cubic_phases (e : Catalog) (s : Finset Site) (a w : Site → ℝ)
    (A : Site → Tensor ℝ) (ha : ∀ x, TT x.1.val (A x)) :
    cubic (∑ x ∈ s, w x • tensor x.1.val (A x) (a x)) =
      ∑ g ∈ cutoff e s, (w g.val.a * w g.val.b * w g.val.d) *
        vertex (tensor g.val.a.1.val (A g.val.a) (a g.val.a))
          (tensor g.val.b.1.val (A g.val.b) (a g.val.b))
          (tensor g.val.d.1.val (A g.val.d) (a g.val.d)) := by
  rw [cubic_covered e]
  · simp only [vertex_smul]
  intro x y z h
  rw [ordered_smul] at h
  exact (ordered_covered e x y z (ha x) (ha y) (ha z) (right_ne_zero_of_mul h)).exists

#print axioms ordered_covered
#print axioms cubic_covered
#print axioms cubic_phases
end Collinear
end ADM.Quantum.EinsteinVertex
