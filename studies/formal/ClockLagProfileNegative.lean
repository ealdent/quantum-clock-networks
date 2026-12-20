import Formal.ClockLagProfileCancel

/-!
Exact cancellation tables. Two, three and four ratios force degrees at least four, five and six even with unbounded test width. With six ratios and at most fourteen ports, degree eight still fails.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagProfile
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LagShape (Domain Level Test Least Rate)
open LotList (row moment)
open scoped Real
variable {a e m n k N D : ℕ} {δ t p u : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def weights2 : Fin 4 → Fin 2 → ℕ :=
  ![![
      64,
      20],
    ![
      351,
      27],
    ![
      576,
      12],
    ![
      294,
      0]]

set_option maxHeartbeats 1400000 in
theorem obstruction2 : Cancels weights2 3 3 := by
  refine ⟨by decide,fun a e h q r y => ?_⟩
  have z : ∀ i : Fin 4, ∀ j : Fin 4, i.val ≤ j.val → j.val ≤ 2*i.val →
      moment weights2 i j 0 + moment weights2 i j 2 =
      moment weights2 i j 1 + moment weights2 i j 3 := by decide
  exact z ⟨a,by omega⟩ ⟨e,by omega⟩ h q

def weights3 : Fin 4 → Fin 3 → ℕ :=
  ![![
      29184,
      15328,
      1280],
    ![
      187272,
      35397,
      405],
    ![
      333312,
      27552,
      0],
    ![
      176064,
      7518,
      0]]

set_option maxHeartbeats 1400000 in
theorem obstruction3 : Cancels weights3 4 4 := by
  refine ⟨by decide,fun a e h q r y => ?_⟩
  have z : ∀ i : Fin 5, ∀ j : Fin 5, i.val ≤ j.val → j.val ≤ 2*i.val →
      moment weights3 i j 0 + moment weights3 i j 2 =
      moment weights3 i j 1 + moment weights3 i j 3 := by decide
  exact z ⟨a,by omega⟩ ⟨e,by omega⟩ h q

def weights4 : Fin 4 → Fin 4 → ℕ :=
  ![![
      1979392000,
      1007843072,
      76220576,
      1804915],
    ![
      13168504368,
      2485884168,
      43532235,
      0],
    ![
      24380448768,
      2060851968,
      0,
      126045],
    ![
      13271328000,
      536258772,
      1179801,
      0]]

set_option maxHeartbeats 1400000 in
theorem obstruction4 : Cancels weights4 5 5 := by
  refine ⟨by decide,fun a e h q r y => ?_⟩
  have z : ∀ i : Fin 6, ∀ j : Fin 6, i.val ≤ j.val → j.val ≤ 2*i.val →
      moment weights4 i j 0 + moment weights4 i j 2 =
      moment weights4 i j 1 + moment weights4 i j 3 := by decide
  exact z ⟨a,by omega⟩ ⟨e,by omega⟩ h q

def weights6 : Fin 4 → Fin 6 → ℕ :=
  ![![
      3809672521784383584109330432,
      2673260998874730343211991040,
      0,
      29697341578788186708930560,
      890224178530043933760128,
      0],
    ![
      30307650635594392597101809664,
      8280087124269510155627320320,
      430571102233240183822331760,
      0,
      690408989320588532545761,
      4125738457612288840365],
    ![
      63843230619317079355806449664,
      10531026122028186669573734400,
      91310129182640333216808960,
      838173849454514411212800,
      429859429424345369060736,
      3792726965668256780160],
    ![
      38177331595399936572144648192,
      3783301113710778586806620160,
      0,
      585993018186582372709560,
      136281937356227235036618,
      1402059003938666196480]]

set_option maxHeartbeats 1400000 in
theorem obstruction6 : Cancels weights6 5 8 := by
  refine ⟨by decide,fun a e h q r y => ?_⟩
  have z : ∀ i : Fin 6, ∀ j : Fin 9, i.val ≤ j.val → j.val ≤ 2*i.val →
      moment weights6 i j 0 + moment weights6 i j 2 =
      moment weights6 i j 1 + moment weights6 i j 3 := by decide
  exact z ⟨a,by omega⟩ ⟨e,by omega⟩ h q

end ClockNetwork.LagProfile
