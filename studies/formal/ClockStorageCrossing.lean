import Formal.ClockStoragePieces

/-!
A conserved effect cannot connect different total energies.
Selecting an arbitrary energy event on either side gives the same sum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Witness Selection
variable {H : Operator X} {u v : X → ℂ} {x y : ℝ}
variable (h : SymmetricOp H) (e : Eigen H x u) (f : Eigen H y v)
include h e f

theorem restriction (M : Operator X) (b : Commute H M) (p : x ≠ y) :
    dot u (M v) = 0 := by
  have a : (y:ℂ)*dot u (M v) = (x:ℂ)*dot u (M v) := by
    have g := h u (M v)
    rw [commute_apply _ _ b,f,map_smul,e,dot_scale_r,dot_scale_l,Complex.conj_ofReal] at g
    exact g
  exact mul_left_cancel₀ (show (y:ℂ)-x ≠ 0 from sub_ne_zero.mpr
    (by exact_mod_cast Ne.symm p)) (by rw [mul_zero,sub_mul,a,sub_self])

variable {r : Reference Y} (B : Reservoir.Basis r.law I)
variable {T : Operator (X × Y)} (c : Commute (joined H r.law) T)
include c
theorem pass (A : Set ℝ) (i j : I) :
    dot (select r B u A x i) (T (piece r B v j)) =
      dot (piece r B u i) (T (select r B v A y j)) := by
  by_cases a : B.energy i+x = B.energy j+y
  · have g : (law r B).takes A x i ↔ (law r B).takes A y j := by
      change B.energy i+x ∈ A ↔ B.energy j+y ∈ A
      rw [a]
    simp only [select,g]
    split
    · rfl
    simp [dot]
  have b := restriction (joined_sym _ _ h r.herm) (tagged r B u x H e i)
    (tagged r B v y H f j) T c a
  unfold select
  split_ifs <;> simp only [b,map_zero] <;> simp [dot]

theorem crossing (A : Set ℝ) :
    dot (product u (slice r B A x)) (T (product v r.state)) =
    dot (product u r.state) (T (product v (slice r B A y))) := by
  rw [← selected,← selected,← pieces r B v,← pieces r B u]
  simp only [map_sum,Grouped.dot_sum_left,dot_sum_r,pass h e f B c A]

end ClockNetwork.Storage
