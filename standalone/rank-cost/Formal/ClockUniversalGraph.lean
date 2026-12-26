import Formal.ClockUniversalEdge

/-!
Summing all nine constraints on a valid cell yields
the five-vertex graph Laplacian. The calculation tests
against an arbitrary vector on the full physical space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
def graphForm {D : Type} [Zero D] [Sub D] [Add D] (f : Flags → D) (l : Flags) :=
  difference f l start onlyA + difference f l start onlyB +
    difference f l onlyB both + difference f l onlyA both +
    difference f l both stored

variable (A B : Family (ZMod d) X) (p : Choice d) (l : Flags)
theorem initialized : residual A B p (row (cell A B p l) p) .initial = 0 := by
  rw [Offset.residual,cell_row]
  have h : answer A B p start = initialState A B := by
    simp [answer,valid,Offset.start,lag,Offset.record,initialState]
  have g : dot (initialState A B) (initialState A B) = 1 := by
    rw [dot_self,initialState,signal_unit,Complex.ofReal_one]
  split
  next e => rw [← e.2,h,g,one_smul,sub_self]
  simp [dot]

theorem forbidden (h : valid l) (m : Flags) (j : ¬valid m) :
    row (cell A B p l) p m = 0 := by
  rw [cell_row,if_neg]
  exact fun e => j (e.2.symm ▸ h)

variable (v : Space d X → ℂ)
theorem cell_form (h : valid l) :
    dot (gram (tests A B) (cell A B p l)) v =
      graphForm (fun m => dot (cell A B p m) v) l := by
  rw [← gram_sym,Offset.form]
  let f (u : Space d X → ℂ) (q : Choice d) := Offset.residual A B q (row u q)
  have t : dot (tests A B (cell A B p l)) (tests A B v) =
      ∑ q, ∑ r, dot (f (cell A B p l) q r) (f v q r) := by
    rw [dot,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [t,sum_eq_single p]
  · have z (u : Device d X → ℂ) : dot 0 u = 0 := by simp [dot]
    obtain ⟨a,b,c,j,k⟩ := routes A B p
    rw [Apparatus.rule_sum]
    unfold f
    rw [initialized,z]
    simp only [Offset.residual,forbidden A B p l h _ (by simp [valid] : ¬valid (false,false,true)),
      forbidden A B p l h _ (by simp [valid] : ¬valid (false,true,true)),
      forbidden A B p l h _ (by simp [valid] : ¬valid (true,false,true)),z,zero_add,add_zero]
    rw [edge A B p l v _ _ (by decide) _ (first_exact _ _) a,
      edge A B p l v _ _ (by decide) _ (second_exact _ _) b,
      edge A B p l v _ _ (by decide) _ (first_exact _ _) c,
      edge A B p l v _ _ (by decide) _ (second_exact _ _) j,
      edge A B p l v _ _ (by decide) _ (write_unitary _).1 k]
    rfl
  · intro q _ e
    refine sum_eq_zero fun r _ => ?_
    have x : f (cell A B p l) q r = 0 := by
      cases r <;> simp [f,Offset.residual,cell_row,e,dot]
    rw [x]
    simp [dot]
  simp

theorem dot_plus {D : Type} [Fintype D] (a b c : D → ℂ) :
    dot (a+b) c = dot a c + dot b c := by rw [← dual,dot_add_r,map_add,dual,dual]

theorem graph_action (h : valid l) :
    gram (tests A B) (cell A B p l) = graphForm (cell A B p) l := by
  apply determine
  intro w
  rw [cell_form A B p l w h]
  have z (t : Prop) [Decidable t] (x : Space d X → ℂ) :
      dot (if t then x else 0) w = if t then dot x w else 0 := by
    split <;> simp [dot]
  simp only [graphForm,difference,dot_plus,z,dot_sub_l]

end ClockNetwork.Universal
