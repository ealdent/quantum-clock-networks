import Formal.ClockUniversalTensor

/-!
Where an observable matrix element vanishes for every
reference vector, the diagonal and reference terms drop
out. The two graph differences must then agree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
variable (L : Model d X Y) (T : Operator (Space d X × Y))
variable (p q : Choice d) (l m : Flags) (r s : Y → ℂ)
theorem graph_left :
    dot (graphForm (fun k => col L p k r) l) (T (col L q m s)) =
      graphForm (fun k => entry L T p q k m r s) l :=
  map_graph (fun x => dot x (T (col L q m s))) (fun _ _ => dot_plus ..)
    (fun _ _ => dot_sub_l ..) (by simp [dot]) _ _

theorem graph_right :
    dot (col L p l r) (T (graphForm (fun k => col L q k s) m)) =
      graphForm (fun k => entry L T p q l k r s) m :=
  map_graph (fun x => dot (col L p l r) (T x))
    (by intros;simp only [map_add,dot_add_r])
    (by intros;simp only [map_sub,dot_sub_r]) (by simp [dot]) _ _

theorem match_edges (t : Sharp L T) (u : valid l) (v : valid m)
    (w : ∀ x y, entry L T p q l m x y = 0) :
    graphForm (fun k => entry L T p q k m r s) l =
      graphForm (fun k => entry L T p q l k r s) m := by
  have f := transfer (law_herm L _ _) (base L T t) (col L p l r) (col L q m s)
  rw [extended _ _ _ _ u,extended _ _ _ _ v,dot_plus,dot_plus,dot_scale_l,dot_scale_l,
    graph_left,map_add,map_add,map_smul,map_smul,dot_add_r,dot_add_r,dot_scale_r,dot_scale_r,
    graph_right,Complex.conj_ofReal] at f
  unfold entry at w
  rw [w,w,w,mul_zero,mul_zero,zero_add,zero_add,add_zero,add_zero] at f
  exact mul_left_cancel₀ (by exact_mod_cast L.active : (L.a:ℂ) ≠ 0) f

end ClockNetwork.Universal
