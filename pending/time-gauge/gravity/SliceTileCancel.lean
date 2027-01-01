import SliceTileColumn

/-! # A resolution fixed once for the entire clock history cancels every separated physical bracket -/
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

/-- A fixed family at resolution δ works at every pair of times. -/
theorem column_skew (hs : max δ |r-t| < chord x y) (v w : E) :
    ⟪column f P hd hu r x v,column f P hd hu t y w⟫_ℂ -
      ⟪column f P hd hu t y v,column f P hd hu r x w⟫_ℂ =
    -⟪v,(G (stamp r)*G (stamp t)-G (stamp t)*G (stamp r)) w⟫_ℂ := by
  let z := ⟪v,(G (stamp r)*G (stamp t)-G (stamp t)*G (stamp r)) w⟫_ℂ
  have hb : max δ |stamp r-stamp t| < chord x y :=
    lt_of_le_of_lt (max_le_max le_rfl (stamp_short r t)) hs
  have ha := (lp.hasSum_inner (𝕜:=ℂ) (column f P hd hu r x v) (column f P hd hu t y w)).sub
    (lp.hasSum_inner (𝕜:=ℂ) (column f P hd hu t y v) (column f P hd hu r x w))
  apply ha.unique
  have ht : HasSum (fun e => -(piece (stamp r) (stamp t) e : ℂ)*z) (-z) := by
    by_cases h : stamp r = stamp t
    · have hz : z = 0 := by simp [z,h]
      simp [hz]
      exact hasSum_zero
    have he := Complex.hasSum_ofReal.mpr (unity h (stamp_unit r t))
    simpa using he.neg.mul_right z
  exact ht.congr_fun (fun e => row_skew f P hu hb e v w)
#print axioms column_skew

end Mesh

end ADM.Slice
