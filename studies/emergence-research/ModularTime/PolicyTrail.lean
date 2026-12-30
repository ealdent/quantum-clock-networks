import ModularTime.FreshParent

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {r n m : ℕ} {l : List (J × Bool)}

theorem backtrack (p : Policy J n)
    (d : ∀ h, Good A B r ((itinerary p h).reverse ++ l)) :
    Good A B (r-n) l ∧
    (Trail A B (r-n) l → ∀ h, Trail A B r ((itinerary p h).reverse ++ l)) := by
  induction p generalizing l with
  | last j y z =>
    exact ⟨d Fin.elim0,fun h _ => h⟩
  | @split n a p q hp hq =>
    have L := hp (l := (a,true)::l) (fun h => by
      simpa only [itinerary,Fin.cons_zero,Fin.tail_cons,if_true,List.reverse_cons,
        List.append_assoc,List.singleton_append] using d (Fin.cons true h))
    have R := hq (l := (a,false)::l) (fun h => by
      simpa only [itinerary,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,if_false,
        List.reverse_cons,List.append_assoc,List.singleton_append] using d (Fin.cons false h))
    have v := parent L.1 R.1
    rw [← Nat.sub_sub]
    refine ⟨v.1,fun t h => ?_⟩
    simp only [itinerary,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases e : h 0
    · exact R.2 (.step t v.2) _
    · exact L.2 (.step t v.2) _

theorem Moments.high (hm : Moments A B m) (nm : n < m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) : Good A B (m-n) (itinerary p h).reverse := by
  intro i hi
  rw [raw_scale,raw_scale]
  exact (hm.fresh nm a0 b0 p opt h hi).smul _

theorem Moments.trail (hm : Moments A B m) (nm : n < m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) : Trail A B (m-n) (itinerary p h).reverse := by
  have u := backtrack (A := A) (B := B) (r := m-n) (l := []) p
    (fun v => by rw [List.append_nil]; exact hm.high nm a0 b0 p opt v)
  simpa only [List.append_nil] using u.2 .start h


end ModularTime.Horizon

