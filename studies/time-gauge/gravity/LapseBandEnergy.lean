import LapseBandCost

/-! # What a two-lapse regularization must pay in its normal energies -/
noncomputable section
namespace ADM.LapseShell.Band
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Finset
set_option maxRecDepth 3400
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S : Type} [CommRing S] (t : Cayley 1 S) (u : Study S E)

/-- The three fixed normal energies. The third one is the primary
normal acting after insertion of the zeroth cosine in the window. -/
theorem energy {N : ℕ} {b A X Y Z : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ A)
    (hs : Lower (t.table u) N b)
    (hl : t.Local u) (hm : ∑ n ∈ range N, M (t.table u) n ≤ A)
    (hx : loading t u N t.L ≤ X)
    (hy : loading t u N (t.M 0) ≤ Y)
    (hz : fluxSum (t.table u) N ≤ Z) :
    3 * (b * harmonic N)^2 ≤
      (15 * U (t.table u) 0 + 262 * X + 256 * Y + 8 * Z) * A := by
  let s := t.table u
  have hv : ∑ n ∈ range N, V s n ≤ X := (back_cost t u N).trans hx
  have hd : drift s N ≤ 16 * (X+Y) :=
    (drift_cost t u hl).trans (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num))
  refine (finite s hb hs).trans
    ((mul_le_mul_of_nonneg_left hm (total_nonneg _ _)).trans (mul_le_mul_of_nonneg_right ?_ ha))
  unfold fluxSum at hz
  unfold drift at hd
  simp only [total,supply,sum_add_distrib,← mul_sum]
  unfold s at hd hv ⊢
  linarith only [hd,hv,hz]
#print axioms energy

end ADM.LapseShell.Band
