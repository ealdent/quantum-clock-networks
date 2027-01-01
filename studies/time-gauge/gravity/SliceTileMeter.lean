import SliceTileTest

/-! # One block meter for the given history at all spatial resolutions -/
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

abbrev Ambient (E K : Type) [NormedAddCommGroup K] :=
  Block.Full E (Space Edge K)

def shifts (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Packets H K) := Block.T E (FiberSum.diag Edge P.U)

def meter (δ t : ℝ) (x : X) : Op (Ambient E K) :=
  if h : 0 < δ ∧ δ ≤ 1 then Block.A (G (stamp t)) (column f P h.1 h.2 t x)
  else 0

theorem meter_eq (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    meter f P δ t x = Block.A (G (stamp t)) (column f P hd hu t x) :=
  dif_pos ⟨hd,hu⟩

theorem meter_cone (hd : 0 < δ) (hu : δ ≤ 1) (hs : max δ |r-t| < chord x y) :
    compress (Block.J E (Space Edge K))
      (meter f P δ r x * meter f P δ t y - meter f P δ t y * meter f P δ r x) = 0 := by
  rw [meter_eq f P hd hu,meter_eq f P hd hu]
  exact Block.comm_zero (column_skew f P hd hu hs)

theorem meter_read (hd : 0 < δ) (hu : δ ≤ 1) (ht : |t| ≤ 1/2) (x : X) :
    compress (Block.J E (Space Edge K)) (meter f P δ t x) = G t := by
  rw [meter_eq f P hd hu,Block.compression,stamp_eq ht]

theorem meter_covariant (δ t : ℝ) (d x : X) (v : Ambient E K) :
    shifts E P d (meter f P δ t x v) = meter f P δ t (d+x) (shifts E P d v) := by
  by_cases h : 0 < δ ∧ δ ≤ 1
  · rw [meter_eq f P h.1 h.2,meter_eq f P h.1 h.2]
    exact Block.covariant _ (column_move f P h.1 h.2 t) d x v
  simp [meter,h]

theorem meter_cont (hg : Continuous G) (δ : ℝ) (x : X) :
    Continuous (fun t => meter f P δ t x) := by
  by_cases h : 0 < δ ∧ δ ≤ 1
  · simp only [meter_eq f P h.1 h.2]
    exact Block.A_continuous (hg.comp stamp_cont) (column_cont f P h.1 h.2 x)
  simp only [meter,dif_neg h]
  exact continuous_const

theorem meter_self (hs : ∀ t, IsSelfAdjoint (G t)) (δ t : ℝ) (x : X) :
    IsSelfAdjoint (meter f P δ t x) := by
  by_cases h : 0 < δ ∧ δ ≤ 1
  · rw [meter_eq f P h.1 h.2]
    exact Block.self (hs _) _
  rw [meter,dif_neg h]
  exact IsSelfAdjoint.zero _
#print axioms meter_eq
#print axioms meter_cone
#print axioms meter_read
#print axioms meter_covariant
#print axioms meter_cont
#print axioms meter_self

end Mesh

end ADM.Slice
