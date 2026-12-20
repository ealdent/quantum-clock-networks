import Formal.ClockCloningEmbedding

/-!
Splitting a placed operator recovers its optimal array and zeros at all other shifts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

variable (b : Bool)

theorem recover (s : Shift d) :
    (packet (place d a b) s).z =
      if s = shiftAt d b then (filters d a b).z else 0 := by
  split
  next e =>
    subst s
    funext q i
    change cut (place d a b) _ _ _ _ = _
    rw [cut,residue_tag]
    have g : place d a b i (i-q) (q+tag d b) = (filters d a b).z q i := by
      simp only [place,sub_sub_cancel,if_true]
    split
    · exact g
    next h =>
      rw [← g]
      exact (not_ne_iff.mp (fun u => h (placed_shift b _ _ _ u))).symm
  next e =>
    funext q i
    change cut (place d a b) _ _ _ _ = 0
    unfold cut
    split
    next h => exact not_ne_iff.mp (fun g => e (h.symm.trans (placed_shift b _ _ _ g)))
    rfl

theorem collapse (f : (ZMod d → Row d) → ℝ) (t : f 0 = 0) :
    ∑ s, f (packet (place d a b) s).z = f (filters d a b).z := by
  rw [sum_eq_single_of_mem (shiftAt d b) (mem_univ _),recover,if_pos rfl]
  intro s _ e
  rw [recover,if_neg e,t]

theorem loads (i : ZMod d) : column (place d a b) i = (filters d a b).load i := by
  rw [← partition]
  exact collapse b (fun z => ∑ q, Complex.normSq (z q i)) (by simp)

theorem recover_first : ∑ s, (packet (place d a b) s).first = (filters d a b).first :=
  collapse b (fun z => weight fun q => ∑ i, z q i) (by simp [weight])

theorem recover_joint : ∑ s, (packet (place d a b) s).joint = (filters d a b).joint :=
  collapse b (fun z => Complex.normSq (∑ q, ∑ i, z q i)) (by simp)

theorem recover_amount :
    Ensemble.amount (pieces (place d a)) = Ensemble.amount (filters d a) := by
  rw [mass_total,Ensemble.amount]
  simp only [loads,Piece.sum_load]

end ClockNetwork.Cloning
