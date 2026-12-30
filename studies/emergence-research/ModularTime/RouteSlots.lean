import ModularTime.RouteRigidity

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n : ℕ}

theorem slot (p : Policy J n) (h : History n) (i : Fin n)
    (v : i.val < (itinerary p h).length) : ((itinerary p h)[i.val]).2 = h i := by
  induction p with
  | last => exact Fin.elim0 i
  | @split n a p q hp hq =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [itinerary,Fin.val_succ,List.getElem_cons_succ]
      split
      · exact hp _ _ _
      exact hq _ _ _

theorem check_slot (p : Policy J n) (h g : History n) (i : Fin n) :
    (h i == g i) ∈ agreement (itinerary p h).reverse (itinerary p g).reverse := by
  let k := n-1-i.val
  have u : k < (agreement (itinerary p h).reverse (itinerary p g).reverse).length := by
    simp only [agreement,List.length_zipWith,List.length_reverse,itinerary_length,min_self]
    unfold k
    omega
  have f (h : History n) : (itinerary p h).length - 1 - k = i.val := by
    rw [itinerary_length]
    unfold k
    omega
  have d := List.getElem_mem u
  unfold agreement at d ⊢
  simp only [List.getElem_zipWith,List.getElem_reverse,f,slot] at d
  exact d

theorem same_start (p : Policy J (n+1)) {h g : History (n+1)} (e : h 0 = g 0)
    (d : ∃ b, ∀ a ∈ agreement (itinerary p h).reverse (itinerary p g).reverse, a = b) :
    h = g := by
  obtain ⟨b,hb⟩ := d
  have u := hb _ (check_slot p h g 0)
  rw [e,beq_self_eq_true] at u
  funext i
  exact beq_iff_eq.mp ((hb _ (check_slot p h g i)).trans u.symm)

theorem decide_route (p : Policy J n) (f : History n → Bool → Bool)
    (h : History n) : route (decideOn p f) h = route p h := by
  rw [route,(settings p f h).1,(settings p f h).2]
  rfl


end ModularTime.Horizon

