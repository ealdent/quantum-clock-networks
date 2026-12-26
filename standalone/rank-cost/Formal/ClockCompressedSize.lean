import Formal.ClockCompressedDecode

/-!
Count the integer labels inside their enclosing box. Only the
decoding implication matters. Ties can only decrease the dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Grouped
abbrev Label (n : ℕ) :=
  Set.Icc (-10*(↑(n-1):ℤ)) (10*(↑(n-1):ℤ)) ×
    (Fin 17 → Set.Icc (-(↑(n-1):ℤ)) (↑(n-1):ℤ))

variable {n : ℕ}
def code (y : Store n) : Label n :=
  (⟨units y,central y⟩,fun i => ⟨digit y i,narrow y i⟩)
def read (a : ℝ) (k : Label n) := decode a k.1.val (fun i => (k.2 i).val)
def bound (n : ℕ) := (20*(n-1)+1)*(2*(n-1)+1)^17

theorem number (n : ℕ) : Fintype.card (Label n) = bound n := by
  have m : Fintype.card (Set.Icc (-10*(↑(n-1):ℤ)) (10*(↑(n-1):ℤ))) =
      20*(n-1)+1 := by rw [Fintype.card_Icc,Int.card_Icc]; omega
  have l : Fintype.card (Set.Icc (-(↑(n-1):ℤ)) (↑(n-1):ℤ)) =
      2*(n-1)+1 := by rw [Fintype.card_Icc,Int.card_Icc]; omega
  unfold Label bound
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,m,l]

theorem decoded (a : ℝ) (y : Store n) : read a (code y) = price n a y :=
  (exact_energy a y).symm

theorem dimension (n : ℕ) (a : ℝ) : Fintype.card (Bin n a) ≤ bound n := by
  rw [← number]
  let encode := code ∘ Function.surjInv (onto n a)
  apply Fintype.card_le_of_injective encode
  intro i j g
  have h (u : Bin n a) : read a (encode u) = u.val := by
    rw [show encode u = code (Function.surjInv (onto n a) u) from rfl,decoded]
    exact congrArg Subtype.val (Function.surjInv_eq (onto n a) u)
  exact Subtype.ext (by rw [← h i,← h j,g])

end ClockNetwork.Compressed
