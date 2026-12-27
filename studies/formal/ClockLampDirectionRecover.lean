import Formal.ClockLampDirectionFilter

/-!
Exact line extraction with a finite error multiplier.
The decoder is written on sequences, but its output depends
only on the specified finite prefix, including for noisy data.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open Onset
variable {Y : Type} [DecidableEq Y] {ω : Y → ℝ} {i j : Y} {S : Finset Y}

theorem remove (S : Finset Y) (e : i ∉ S)
    (g : ∀ j ∈ S, rotation (ω i) h ≠ rotation (ω j) h) :
    ∃ (L : (ℕ → ℂ) → ℂ) (K : ℝ), 0 < K ∧ Bounded L K (S.card+1) ∧
      ∀ c, L (grid (insert i S) ω h c) = c i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun x => x 0,1,one_pos,fun x y ε l => ?_,fun c => ?_⟩
    · rw [one_mul]
      exact l 0 (by simp)
    simp [grid,Onset.signal,rotation]
  | @insert j S p ih =>
    have m : i ≠ j := fun x => e (mem_insert.mpr (Or.inl x))
    have n : i ∉ S := fun x => e (mem_insert_of_mem x)
    obtain ⟨L,K,v,b,r⟩ := ih n (fun k t => g k (mem_insert_of_mem t))
    let d := rotation (ω i) h - rotation (ω j) h
    have w : d ≠ 0 := sub_ne_zero.mpr (g j (mem_insert_self ..))
    have z : 0 < ‖d‖ := norm_pos_iff.mpr w
    refine ⟨fun x => L (eliminate (ω j) h x)/d,K*2/‖d‖,by positivity,?_,fun c => ?_⟩
    · rw [card_insert_of_notMem p]
      intro x y ε l
      rw [← sub_div,norm_div]
      apply (div_le_div_of_nonneg_right (b _ _ (2*ε) ?_) z.le).trans_eq
      · ring
      exact fun k a => double_error _ _ k (l k (by omega)) (l _ (by omega))
    dsimp only
    rw [insert_comm,erase_line (show j ∉ insert i S by simp [m.symm,p]),r]
    exact mul_div_cancel_right₀ _ w

theorem recover (p : Resolved a h) {e : Edge} (j : e ∈ lines) :
    ∃ (L : (ℕ → ℂ) → ℂ) (K : ℝ), 0 < K ∧ Bounded L K 14 ∧
      ∀ c, L (grid lines (frequency a) h c) = c e := by
  have x : ∀ i ∈ lines.erase e, rotation (frequency a e) h ≠ rotation (frequency a i) h :=
    fun i g q => (mem_erase.mp g).1 (p (mem_erase.mp g).2 j q.symm)
  simpa only [card_erase_of_mem j,count,insert_erase j] using
    remove _ (notMem_erase _ _) x

end ClockNetwork.LampDirection
