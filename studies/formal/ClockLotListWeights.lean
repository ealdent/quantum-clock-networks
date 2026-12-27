import Formal.ClockLotSignThreshold

/-!
Integer witnesses for the first three and first five members of the geometric list. Each certificate cancels all powers affordable below its target cap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotList
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LotFrame (Physical Reads)
open LagMoment (Terms)
open scoped Real
variable {a e m n k : ℕ} {δ : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def first (m : ℕ) (l : m ≤ 7) (δ : ℝ) : Set ℝ :=
  Set.range fun j : Fin m => gap δ (j.castLE l)

def moment (W : Fin 4 → Fin m → ℕ) (a e : ℕ) (i : Fin 4) :=
  radius i ^ a * ∑ j : Fin m, W i j * (2^j.val) ^ e

def Certificate (W : Fin 4 → Fin m → ℕ) (k : ℕ) :=
  (∀ i j, 0 < W i j) ∧ ∀ a e : ℕ, a ≤ e → e ≤ 2*a → a ≤ k →
    moment W a e 0 + moment W a e 2 = moment W a e 1 + moment W a e 3

def three : Fin 4 → Fin 3 → ℕ :=
  ![![532896, 7556352, 8736],
    ![18854829, 5997564, 2210355],
    ![28697824, 2344704, 3413600],
    ![13666786, 192192, 1632386]]

def five : Fin 4 → Fin 5 → ℕ :=
  ![![56743465713268450557952,
      20195778356626390253568,
      15608518577065050742784,
      773442448211295614976, 660467602741395456],
    ![356650299721348735281984,
      112981191489235891535616,
      7152165755274919108968,
      613918419194154543777,
      65500111517580453042],
    ![626405917477585116037120,
      71844064066355144687616,
      6190293268585946963968,
      315241039872298862592,
      77862720816939421696],
    ![297860330683848965991168,
      20195778356626390253568,
      2524527333545193897984,
      78815800593806524416,
      32716464803736947205]]

set_option maxHeartbeats 800000 in
theorem triple : Certificate three 3 := by
  refine ⟨by decide,fun a e h q c => ?_⟩
  have u : ∀ i : Fin 4, ∀ j : Fin 7, i.val ≤ j.val → j.val ≤ 2*i.val →
      moment three i j 0 + moment three i j 2 =
      moment three i j 1 + moment three i j 3 := by decide
  exact u ⟨a,by omega⟩ ⟨e,by omega⟩ h q

set_option maxHeartbeats 800000 in
theorem quintet : Certificate five 4 := by
  refine ⟨by decide,fun a e h q c => ?_⟩
  have u : ∀ i : Fin 5, ∀ j : Fin 9, i.val ≤ j.val → j.val ≤ 2*i.val →
      moment five i j 0 + moment five i j 2 =
      moment five i j 1 + moment five i j 3 := by decide
  exact u ⟨a,by omega⟩ ⟨e,by omega⟩ h q

end ClockNetwork.LotList
