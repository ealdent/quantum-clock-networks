import Formal.ClockGroupedTransfer

/-!
The bank energy remains on the original system. Only the scaled
preparation energy is transferred to the reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection Witness
variable {K : Operator X} {E : I → ℝ} {a : ℝ} (P : Bands K E)
variable {r : Reference Y} (T : Shift (fun i => a * E i) r Z)
variable (F : Operator X) (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)
include f s c

theorem piece (i : I) (u : X → ℂ) (v : Y → ℂ) :
    product (P.part i ((F+(a:ℂ) • K) u)) (T.move i v) +
      product (P.part i u) (T.move i (r.law v)) =
    joined F T.out (product (P.part i u) (T.move i v)) := by
  rw [Universal.tensor_action,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    commute_apply _ _ (P.commute F f c i),P.acts s,← T.energy]
  funext z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,product,Complex.ofReal_mul]
  ring

theorem conserves (u : X × Y → ℂ) :
    transfer P T (joined (F+(a:ℂ) • K) r.law u) = joined F T.out (transfer P T u) := by
  apply extend ((transfer P T).comp (joined (F+(a:ℂ) • K) r.law))
    ((joined F T.out).comp (transfer P T))
  intro x y
  rw [LinearMap.comp_apply,Universal.tensor_action,map_add,on_product,on_product,
    LinearMap.comp_apply,on_product,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => piece P T F f s c i x y

end ClockNetwork.Grouped
