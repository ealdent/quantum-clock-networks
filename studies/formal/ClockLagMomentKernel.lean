import Formal.ClockBlindStepReader

/-!
A rescaled finite moment matrix approaches the identity. Its adjugate therefore sends any fixed finite collection of strictly positive vectors to strictly positive vectors for small scales.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagMoment
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
open scoped Real Matrix
variable {N i j e a b k m n : ℕ} {h u δ p t x : ℝ} {S : Set ℝ}
open PortPoly (Witness)
open PortCut (Ordered changes candidates)

abbrev Keys (N : ℕ) := Fin (N+1)

def distance (i j : ℕ) := (i-j)^2 + (j-i)^2

def kernel (N : ℕ) (h : ℝ) : Matrix (Keys N) (Keys N) ℝ :=
  fun i j => h ^ distance i j

def solve (h : ℝ) (v : Keys N → ℝ) := (kernel N h).adjugate *ᵥ v

theorem start (N : ℕ) : kernel N 0 = 1 := by
  ext i j
  rw [Matrix.one_apply,kernel]
  split
  · next g => simp [g,distance]
  next g =>
    have r : (i:ℕ) ≠ (j:ℕ) := fun q => g (Fin.ext q)
    have q : distance i j ≠ 0 := by
      unfold distance
      rcases r.lt_or_gt with b|b
      · exact ne_of_gt (add_pos_of_nonneg_of_pos (Nat.zero_le _) (pow_pos (by omega) _))
      exact ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos (by omega) _) (Nat.zero_le _))
    exact zero_pow q

theorem smooth (N : ℕ) : Continuous (kernel N) :=
  continuous_matrix (fun _ _ => continuous_id.pow _)

theorem stays (v : Keys N → ℝ) (g : ∀ i, 0 < v i) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, 0 < solve h v i := by
  have q : Continuous (fun h => solve h v) :=
    (smooth N).matrix_adjugate.matrix_mulVec continuous_const
  refine eventually_all.mpr (fun i => ?_)
  have p : 0 < solve 0 v i := by
    simpa only [solve,start,Matrix.adjugate_one,Matrix.one_mulVec] using g i
  exact ((continuous_apply i).comp q).continuousAt.eventually (lt_mem_nhds p)

theorem equation (v : Keys N → ℝ) (h : ℝ) (i : Keys N) :
    (∑ j : Keys N, (kernel N h) i j * solve h v j) = (kernel N h).det * v i := by
  change ((kernel N h) *ᵥ solve h v) i = _
  rw [solve,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

end ClockNetwork.LagMoment
