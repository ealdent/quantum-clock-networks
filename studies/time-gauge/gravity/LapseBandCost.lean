import LapseBandCutoff

/-! # From measured defects to the two backward multiplication costs -/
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

def drift (s : Array 1 E) (N : ℕ) := ∑ n ∈ range N, s.defect (ray n) 0
def fluxSum (s : Array 1 E) (N : ℕ) := ∑ n ∈ range N, s.skew (ray n) 0 / r n

theorem account (s : Array 1 E) {N : ℕ} {X Y Z A : ℝ}
    (hm : ∑ n ∈ range N, M s n ≤ A)
    (hd : drift s N ≤ X) (hv : ∑ n ∈ range N, V s n ≤ Y)
    (hf : fluxSum s N ≤ Z) :
    3 * (∑ n ∈ range N, signal s n / r n)^2 ≤
      (15 * U s 0 + 16 * X + 6 * Y + 8 * Z) * A := by
  have ha : 0 ≤ A := (sum_nonneg fun n _ => power_nonneg _).trans hm
  refine (measured s N).trans ((mul_le_mul_of_nonneg_left hm (total_nonneg s N)).trans
    (mul_le_mul_of_nonneg_right ?_ ha))
  rw [total]
  simp only [supply,sum_add_distrib,← mul_sum]
  unfold drift at hd
  unfold fluxSum at hf
  linarith only [hd,hf,hv]

def loading (N : ℕ) (p : S) := ∑ n ∈ range (N+1), t.cost u p n

theorem drift_cost {N : ℕ} (h : t.Local u) :
    drift (t.table u) N ≤ 16 * (loading t u N t.L + loading t u N (t.M 0)) := by
  let c n := t.cost u t.L n + t.cost u (t.M 0) n
  have hc (n : ℕ) : 0 ≤ c n := add_nonneg (t.cost_nonneg _ _ _) (t.cost_nonneg _ _ _)
  have hb : (∑ n ∈ range N, c n) ≤ ∑ n ∈ range (N+1), c n := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (hc _)
  have hd : (∑ n ∈ range N, c (n+1)) ≤ ∑ n ∈ range (N+1), c n := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (hc _)
  have he : (∑ n ∈ range (N+1), c n) = loading t u N t.L + loading t u N (t.M 0) :=
    sum_add_distrib
  refine (sum_le_sum (s:=range N) fun n _ => t.edge_le u h n).trans ?_
  change ∑ n ∈ range N, 8 * (c n + c (n+1)) ≤ _
  rw [← mul_sum,sum_add_distrib]
  linarith only [hb,hd,he]

theorem back_cost (N : ℕ) : (∑ n ∈ range N, V (t.table u) n) ≤ loading t u N t.L := by
  rw [loading,sum_range_succ]
  exact le_add_of_nonneg_right (t.cost_nonneg u t.L N)
#print axioms account
#print axioms drift_cost
#print axioms back_cost

end ADM.LapseShell.Band
