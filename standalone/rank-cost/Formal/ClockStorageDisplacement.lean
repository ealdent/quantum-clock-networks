import Formal.ClockStorageEstimate

/-!
Selecting an arbitrary joint energy event bounds the change in
reference probabilities under a visible energy displacement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Selection Witness
variable {H P : Operator X} {u v : X → ℂ} {x y : ℝ}
variable {r : Reference Y} (B : Reservoir.Basis r.law I)
variable {T : Operator (X × Y)} (s : SymmetricOp H) (b : Sharp P)
variable (h : Eigen H x u) (k : Eigen H y v)
variable (e : Effect T) (c : Commute (joined H r.law) T)

include s b h k e c in
theorem identity (A : Set ℝ) :
    dot (defect P r T u) (product v (slice r B A y)) -
      dot (product u (slice r B A x)) (defect P r T v) =
    dot u (P v) * (((law r B).mass A x - (law r B).mass A y:ℝ):ℂ) := by
  rw [defect,defect,dot_sub_l,dot_sub_r,crossing s h k B c A,
    e.herm,dot_product,dot_product,overlap,opposite,b.herm,Complex.ofReal_sub]
  ring

include s b h k in
theorem variation {ε : ℝ} (l : 0 ≤ ε) (z : reads H P r ε) (A : Set ℝ) :
    ‖dot u (P v)‖ * |(law r B).mass A x - (law r B).mass A y| ≤
    2 * Real.sqrt (weight u * weight v) * Real.sqrt ε := by
  obtain ⟨M,f,g,a⟩ := z
  have w := (norm_sub_le _ _).trans (add_le_add (other_cost B l b f a u v A y)
    (cost B l b f a u v A x))
  rw [identity B s b h k f g,norm_mul,Complex.norm_real,Real.norm_eq_abs] at w
  exact w.trans_eq (by ring)

end ClockNetwork.Storage
