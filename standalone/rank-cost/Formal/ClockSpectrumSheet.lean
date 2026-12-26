import Formal.ClockSpectrumCommon

/-!
Superpose the transported cells with arbitrary source amplitudes.
The graph and the initial penalty act only on the word coordinate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection Universal

variable (A B : Family (ZMod d) X) (α β : Source d) (w : Device d X → ℂ)
def sheet (l : Flags) :=
  ∑ p, inputs α β p • fiber A B w p l

theorem entry (l : Flags) (p : Choice d) (m : Flags) (z : Device d X) :
    sheet A B α β w l (p,m,z) =
      if m=l then inputs α β p * track A B p l w z else 0 := by
  rw [sheet,sum_apply,sum_eq_single p]
  · simp [fiber]
  · intro q _ e
    simp [fiber,Ne.symm e]
  simp

omit [Fintype X] in
theorem fuse (l : Flags) (f : Choice d → Flags → Space d X → ℂ) (c : Offset.Policy d) :
    (∑ p, c p • graphForm (f p) l) =
      graphForm (fun m => ∑ p, c p • f p m) l := by
  have g (a b : Flags) : (∑ p, c p • Universal.difference (f p) l a b) =
      Universal.difference (fun m => ∑ p, c p • f p m) l a b := by
    unfold Universal.difference
    split_ifs <;> simp [smul_sub,sum_sub_distrib]
  simp only [graphForm,smul_add,sum_add_distrib,g]

theorem graph (r : ℝ) (g : Rate (initialState A B) w r) (l : Flags) :
    gram (tests A B) (sheet A B α β w l) =
      graphForm (sheet A B α β w) l + (toll r l:ℂ) • sheet A B α β w l := by
  simp only [sheet,map_sum,map_smul,common A B w _ l r g,smul_add,sum_add_distrib]
  rw [fuse (d:=d) l (fiber A B w) (inputs α β),smul_sum]
  exact congrArg (graphForm (sheet A B α β w) l + ·) (sum_congr rfl fun _ _ => smul_comm ..)

end ClockNetwork.Spectrum
