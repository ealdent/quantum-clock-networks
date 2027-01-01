import SliceTileMeter

/-! # The full common representation and its inverse resolution cost -/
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
variable [CompleteSpace E] [CompleteSpace K]
open FiberSum

theorem meter_price (hg : Continuous G) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ t x, ‖meter f P δ t x‖ ≤ M/δ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hg.continuousOn
  let Q := 9408*π^3*f.D
  have hp : 0 < Q := by
    have := f.price
    unfold Q
    positivity
  refine ⟨|B| + Real.sqrt Q,by positivity,?_⟩
  intro δ hd hu t x
  rw [meter_eq f P hd hu]
  have ht := (hB (stamp t) (abs_le.mp (stamp_le t))).trans (le_abs_self B)
  have hc : ‖column f P hd hu t x‖ ≤ Real.sqrt Q / δ := by
    apply (sq_le_sq₀ (norm_nonneg (column f P hd hu t x)) (by positivity)).mp
    rw [div_pow,Real.sq_sqrt hp.le]
    exact column_bound f P hd hu t x
  rw [add_div]
  exact (Block.bound_sharp _ _).trans (add_le_add
    (ht.trans (le_div_self (abs_nonneg _) hd hu)) hc)

theorem meter_realizes (hg : Continuous G) (hsa : ∀ t, IsSelfAdjoint (G t)) :
    ∃ M : ℝ, Realizes (Block.J E (Space Edge K)) (shifts E P) (meter f P) G (1/2) M := by
  obtain ⟨M,hM,hm⟩ := meter_price f P hg
  refine ⟨M,by norm_num,hM,?_,?_,?_,?_,meter_self f P hsa,meter_cont f P hg,
    meter_covariant f P,hm,fun hd hu ht x => meter_read f P hd hu ht x,
    fun hd hu hs => meter_cone f P hd hu hs⟩
  · exact Block.T_zero E (LinearIsometry.ext (diag_zero P.zero))
  · exact Block.T_add E (fun d e => LinearIsometry.ext (diag_add P.add d e))
  · exact Block.T_continuous E (diag_continuous P.continuous)
  · exact Block.fixed E (fun _ hv => diag_fixed (fun {v} => P.noFixed v) hv)
#print axioms meter_price
#print axioms meter_realizes

end Mesh

end ADM.Slice
