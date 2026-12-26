import Formal.ClockCompressedWidths

/-!
Combine the six normalized tuples. The rational coordinate picks
up the remaining freedom in each, with weight two for the quartic.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

abbrev Forms (n : ℕ) :=
  Flat n 3 × Flat n 3 × Flat n 5 × Flat n 5 × Flat n 4 × Flat n 3

variable {n : ℕ}
def space (x : Forms n) := 13*(n-1) + widthOf x.1 + widthOf x.2.1 +
    widthOf x.2.2.1 + widthOf x.2.2.2.1 + 2*widthOf x.2.2.2.2.1 +
    widthOf x.2.2.2.2.2
abbrev Ledger (n : ℕ) := (x : Forms n) × Fin (space x + 1)

def limit (n : ℕ) :=
  let a := ways n 3
  let b := ways n 4
  let c := ways n 5
  (13*(n-1)+1)*a^3*b*c^2 + 3*(n-1)^3*a^2*b*c^2 +
    2*(n-1)^4*a^3*c^2 + 2*(n-1)^5*a^3*b*c

set_option maxHeartbeats 950000 in
theorem ledger_size (n : ℕ) : Fintype.card (Ledger n) = limit n := by
  unfold Ledger limit
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Forms,Fintype.sum_prod_type,space,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum,Fintype.card_prod,total_width,count]
  ring

end ClockNetwork.Compressed
