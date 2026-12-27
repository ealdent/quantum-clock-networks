import Formal.ClockFiber
import Formal.ClockRadial

/-!
An edge in the position model can be lifted at every initial color.
Motion in either direction permutes the colors. The estimate includes
states with invalid records and uses the complete sum of edge costs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} (f : Policy (graph n) B)
variable (e : (n:ZMod q) ≠ 0)
include e

omit [NeZero q] in
theorem lift_link (a b : State (graph n) B) (k : Link f a b) :
    ∃ σ : ZMod q ≃ ZMod q, ∀ c, Bond f (put c a) (put (σ c) b) := by
  obtain ⟨t,x⟩ := a
  obtain ⟨j,y⟩ := b
  rcases k with ⟨h,i,k⟩ | ⟨h,k,d,r⟩
  · change t = j at h
    subst j
    refine ⟨Equiv.refl _, fun c => ?_⟩
    rcases k with l|l
    · exact lift_turn f (one t c e) l
    exact (lift_turn f (one t c e) l).symm
  change x = y at h
  subst y
  change j = t - 1 ∨ j = t + 1 at k
  rcases k with k|k
  · have s := eq_sub_iff_add_eq.mp k
    subst t
    refine ⟨(Equiv.addRight 1).symm, fun c => Or.inr ⟨rfl,j,Or.inr ?_,r,d⟩⟩
    have b := turn_color j ((Equiv.addRight 1).symm c) e
    have s : (Equiv.addRight 1).symm c + 1 = c := (Equiv.addRight 1).apply_symm_apply c
    rw [s] at b
    exact b
  subst j
  exact ⟨Equiv.addRight 1, fun c => Or.inr ⟨rfl,t,Or.inl (turn_color t c e),d,r⟩⟩

def reduce (u : Space n q B → ℂ) (a : State (graph n) B) :=
  radius (fun c : ZMod q => u (put c a))

variable (u : Space n q B → ℂ)

omit e in
theorem reduced_sq (a : State (graph n) B) :
    Complex.normSq (reduce u a) = ∑ c : ZMod q, Complex.normSq (u (put c a)) :=
  radius_sq _

theorem edge_le (a b : State (graph n) B) :
    Laplacian.edge (Link f) (reduce u) a b ≤
      ∑ c : ZMod q, ∑ d : ZMod q, Laplacian.edge (Bond f) u (put c a) (put d b) := by
  by_cases k : Link f a b
  · obtain ⟨σ,l⟩ := lift_link f e a b k
    rw [Laplacian.edge,if_pos k]
    refine (matching _ _ σ).trans (sum_le_sum fun c _ => ?_)
    refine le_trans ?_ (single_le_sum (f := fun d => Laplacian.edge (Bond f) u
        (put c a) (put d b)) (fun _ _ => Laplacian.edge_nn ..) (mem_univ (σ c)))
    change Complex.normSq (u (put c a) - u (put (σ c) b)) ≤
      Laplacian.edge (Bond f) u (put c a) (put (σ c) b)
    rw [Laplacian.edge,if_pos (l c)]
  rw [Laplacian.edge,if_neg k]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Laplacian.edge_nn ..

variable [Fintype B]

theorem movement_le :
    (∑ a, ∑ b, Laplacian.edge (Link f) (reduce u) a b) ≤
       ∑ x, ∑ y, Laplacian.edge (Bond f) u x y := by
  refine le_trans ?_ (fiber_le e _ (fun _ => sum_nonneg fun _ _ => Laplacian.edge_nn ..))
  apply sum_le_sum
  intro a _
  refine le_trans (sum_le_sum (s := univ) fun b _ => edge_le f e u a b) ?_
  rw [sum_comm]
  exact sum_le_sum fun _ _ => fiber_le e _ fun _ => Laplacian.edge_nn ..

end ClockNetwork.Wall
