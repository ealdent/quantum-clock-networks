import SliceTileMotion
import SliceDirectSum

/-! # Bounded continuous auxiliary amplitude for the whole family of cell pairs -/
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
open FiberSum
variable (hd : 0 < δ) (hu : δ ≤ 1)

def column (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) : E →L[ℂ] Space Edge K :=
  lift (row f P δ (stamp t) x) (rows_sum f P hd hu (stamp_le t) x)

theorem column_apply (t : ℝ) (x : X) (v : E) (e : Edge) :
    column f P hd hu t x v e = row f P δ (stamp t) x e v := rfl

theorem column_bound (t : ℝ) (x : X) :
    ‖column f P hd hu t x‖^2 ≤ 9408*π^3*f.D/δ^2 :=
  (lift_norm_sq (rows_sum f P hd hu (stamp_le t) x)).trans (rows_bound f P hd hu (stamp_le t) x)

theorem column_move (t : ℝ) (d x : X) (v : E) :
    FiberSum.diag Edge P.U d (column f P hd hu t x v) = column f P hd hu t (d+x) v :=
  diag_lift _ _ (fun e => row_move _ _ _ _ _ _ e v)

theorem gap_sum (x : X) (r t : ℝ) :
    ‖column f P hd hu r x - column f P hd hu t x‖^2 ≤
      ∑' n, sliceGap f P δ x r t n := by
  have hr := rows_sum f P hd hu (stamp_le r) x
  have ht := rows_sum f P hd hu (stamp_le t) x
  apply (lift_dist hr ht).trans_eq
  rw [(summable_dist hr ht).tsum_prod]
  apply tsum_congr
  intro n
  exact tsum_eq_sum fun p hp => by
    rw [cover_zero f P δ r x hp,cover_zero f P δ t x hp,sub_self,norm_zero]
    norm_num

theorem column_cont (x : X) : Continuous (fun t => column f P hd hu t x) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  refine (Metric.continuousAt_iff (f:=fun t => column f P hd hu t x) (a:=r)).mpr ?_
  intro ε hε
  have hv : ∑' n, sliceGap f P δ x r r n < ε^2 := by
    simpa [sliceGap] using pow_pos hε 2
  obtain ⟨d,he,hw⟩ := Metric.mem_nhds_iff.mp
    ((gaps_cont f P hd hu x r).continuousAt.preimage_mem_nhds (gt_mem_nhds hv))
  refine ⟨d,he,fun {t} ht => ?_⟩
  rw [dist_comm]
  change ‖column f P hd hu r x - column f P hd hu t x‖ < ε
  exact (sq_lt_sq₀ (norm_nonneg (column f P hd hu r x - column f P hd hu t x)) hε.le).mp
    ((gap_sum f P hd hu x r t).trans_lt (hw (Metric.mem_ball.mpr ht)))
#print axioms column_apply
#print axioms column_bound
#print axioms column_move
#print axioms gap_sum
#print axioms column_cont

end Mesh

end ADM.Slice
