import Formal.ClockApparatusPullback

/-!
Assemble finitely many experiments into independent
blocks. A register carrying a classical choice can be kept
throughout and the input space can be reindexed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Selection
variable {I : Type} [Fintype I]
variable (e : I × X ≃ Y)

def slice (u : Y → ℂ) (i : I) (x : X) := u (e (i,x))
def byLabel (M : I → Operator X) : Operator Y where
  toFun u y := M (e.symm y).1 (slice e u (e.symm y).1) (e.symm y).2
  map_add' u v := by
    funext y
    have f (i : I) : slice e (u+v) i = slice e u i + slice e v i := rfl
    simp only [f,map_add,Pi.add_apply]
  map_smul' c u := by
    funext y
    have f (i : I) : slice e (c • u) i = c • slice e u i := rfl
    simp only [f,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

variable (M : I → Operator X) (u v : Y → ℂ)
omit [Fintype I] [Fintype X] [Fintype Y] in
theorem inside (i : I) :
    slice e (byLabel e M u) i = M i (slice e u i) := by
  funext x
  change M (e.symm (e (i,x))).1 (slice e u (e.symm (e (i,x))).1) (e.symm (e (i,x))).2 = _
  rw [e.symm_apply_apply]

theorem split_dot :
    dot u v = ∑ i, dot (slice e u i) (slice e v i) := by
  rw [dot,← Equiv.sum_comp e,Fintype.sum_prod_type];rfl

theorem split_weight :
    weight u = ∑ i, weight (slice e u i) := by
  rw [weight,← Equiv.sum_comp e,Fintype.sum_prod_type];rfl

theorem split_mean :
    mean (byLabel e M) u = ∑ i, mean (M i) (slice e u i) := by
  rw [mean,split_dot e]
  simp only [inside,Complex.re_sum,mean]

theorem byLabel_herm (s : ∀ i, SymmetricOp (M i)) : SymmetricOp (byLabel e M) := by
  intro x y
  rw [split_dot e,split_dot e (byLabel e M x)]
  exact sum_congr rfl fun i _ => by rw [inside,inside,s i]

theorem byLabel_effect (s : ∀ i, Effect (M i)) : Effect (byLabel e M) := by
  refine ⟨byLabel_herm e M (fun i => (s i).herm),?_,?_⟩
  · intro x
    rw [split_mean]
    exact sum_nonneg fun i _ => (s i).lower _
  intro x
  rw [split_mean,split_weight e]
  exact sum_le_sum fun i _ => (s i).upper _

end ClockNetwork.Apparatus
