import SliceTileRate

/-! # Finite overlap gives an inverse square bound for the entire auxiliary output -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}
variable (f : Factors G H) (P : Packets H K)

/-- The sum over cell labels is genuinely finite at each scale and time.
The finite bound is independent of how rapidly the times approach. -/
def energy (δ t : ℝ) (x : X) (n : ℕ) :=
  ∑' p : ℤ × ℤ, ‖row f P δ t x (n,p)‖^2

theorem cell_sum (δ t : ℝ) (x : X) (n : ℕ) :
    HasSum (fun p => ‖row f P δ t x (n,p)‖^2)
      (∑ p ∈ strip n t, ‖row f P δ t x (n,p)‖^2) :=
  hasSum_sum_of_ne_finset_zero fun p hp => by rw [row_zero f P _ _ hp,norm_zero]; norm_num

theorem energy_bound (hd : δ ≤ 1) (ht : |t| ≤ 1) (x : X) (n : ℕ) :
    energy f P δ t x n ≤ 196 * rate f n δ := by
  rw [energy,(cell_sum f P δ t x n).tsum_eq]
  apply le_trans (Finset.sum_le_sum (s:=strip n t) fun p _ => row_bound f P hd ht x (n,p))
  simp [strip_card]

theorem energy_nonneg (δ t : ℝ) (x : X) (n : ℕ) : 0 ≤ energy f P δ t x n :=
  tsum_nonneg fun _ => sq_nonneg _

theorem energy_sum (hd : 0 < δ) (hu : δ ≤ 1) (ht : |t| ≤ 1) (x : X) :
    Summable (energy f P δ t x) :=
  .of_nonneg_of_le (energy_nonneg f P δ t x) (energy_bound f P hu ht x)
    ((rate_summable f hd).mul_left 196)

theorem rows_sum (hd : 0 < δ) (hu : δ ≤ 1) (ht : |t| ≤ 1) (x : X) :
    Summable (fun e => ‖row f P δ t x e‖^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  exact ⟨fun n => (cell_sum f P δ t x n).summable,energy_sum f P hd hu ht x⟩

theorem rows_bound (hd : 0 < δ) (hu : δ ≤ 1) (ht : |t| ≤ 1) (x : X) :
    ∑' e, ‖row f P δ t x e‖^2 ≤ 9408*π^3*f.D/δ^2 := by
  rw [(rows_sum f P hd hu ht x).tsum_prod]
  refine ((energy_sum f P hd hu ht x).tsum_le_tsum (energy_bound f P hu ht x)
    ((rate_summable f hd).mul_left 196)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (rate_bound f hd) (by norm_num : (0:ℝ) ≤ 196)).trans_eq
    (by ring)
#print axioms cell_sum
#print axioms energy_bound
#print axioms energy_nonneg
#print axioms energy_sum
#print axioms rows_sum
#print axioms rows_bound

end Mesh

end ADM.Slice
