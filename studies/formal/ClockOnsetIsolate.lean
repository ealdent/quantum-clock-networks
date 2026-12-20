import Formal.ClockOnsetLimits

/-!
Eliminate all frequencies except one by successive shifted differences. The coefficient error pays the product of phase separations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
variable {Y : Type} {ω : Y → ℝ} {c : Y → ℂ}

theorem isolate [DecidableEq Y] (S : Finset Y) (ω : Y → ℝ) (c : Y → ℂ) (i : Y)
    (u : i ∉ S) (T h : ℝ) {ε : ℝ}
    (b : ∀ m ≤ S.card, ‖signal (insert i S) ω c (point T h m)‖ ≤ ε) :
    ‖c i‖ * (∏ j ∈ S, ‖rotation (ω i) h - rotation (ω j) h‖) ≤ 2^S.card * ε := by
  induction S using Finset.induction_on generalizing c ε with
  | empty =>
    simpa [signal,mod_one] using b 0 (by simp)
  | @insert j S a ih =>
    obtain ⟨q,l⟩ := not_or.mp (mt mem_insert.mpr u)
    rw [card_insert_of_notMem a,prod_insert a,pow_succ]
    have t (m : ℕ) (v : m ≤ S.card) :
        ‖signal (insert i S) ω (residual ω c j h) (point T h m)‖ ≤ 2*ε := by
      rw [← difference (insert i S) ω c j (mt mem_insert.mp (not_or.mpr ⟨Ne.symm q,a⟩)),
        insert_comm j i,← point_step]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,mod_one,mul_one,two_mul]
      rw [card_insert_of_notMem a] at b
      exact add_le_add (b _ (by omega)) (b _ (by omega))
    have r := ih _ l t
    rw [residual,norm_mul,mul_assoc,← mul_assoc _ 2] at r
    exact r

def Separated (S : Finset ℝ) (h : ℝ) :=
  Set.InjOn (fun x => rotation x h) (S : Set ℝ)

def sep (S : Finset ℝ) (h i : ℝ) :=
  ∏ j ∈ S.erase i, ‖rotation i h - rotation j h‖

theorem sep_pos {S : Finset ℝ} {h : ℝ} (a : Separated S h) {i} (u : i ∈ S) : 0 < sep S h i :=
  prod_pos fun _ w => norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun r => (mem_erase.mp w).1 (a (mem_erase.mp w).2 u r.symm)))

end ClockNetwork.Onset
