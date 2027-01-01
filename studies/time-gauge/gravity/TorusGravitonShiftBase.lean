import TorusGravitonOp

/-! # Neutral pair matrix units and a truncated downward shift -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral vacuum Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {ε : ℝ}

def restricted (i : Site) (n m : ℕ) : End :=
  ((E i n m).comp neutral.subtypeL).codRestrict neutral (fun x => E_preserves_neutral i n m x.property)

theorem restricted_apply (i : Site) (n m : ℕ) (x : ↥neutral) :
    (restricted i n m x).val = E i n m x.val := rfl

theorem restricted_adjoint (i : Site) (n m : ℕ) :
    (restricted i n m).adjoint = restricted i m n := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪E i n m x.val,y.val⟫_ℂ = ⟪x.val,E i m n y.val⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,E_adjoint]

theorem restricted_mul (i : Site) (n m a b : ℕ) :
    restricted i n m * restricted i a b = if m = a then restricted i n b else 0 := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  rw [ContinuousLinearMap.mul_apply,restricted_apply,restricted_apply,
    ← ContinuousLinearMap.mul_apply,E_mul]
  split <;> rfl

theorem restricted_commute (h : i ≠ j) (n m a b : ℕ) :
    Commute (restricted i n m) (restricted j a b) := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  change (E i n m * E j a b) x.val = (E j a b * E i n m) x.val
  rw [(E_commute h n m a b).eq]

/-- Lower the equal occupations at both ends of the wave pair for inputs 1 through N. -/
def down (i : Site) (N : ℕ) : End :=
  ∑ n ∈ Finset.range N, restricted i n (n+1)

theorem down_adjoint (i : Site) (N : ℕ) :
    (down i N).adjoint = ∑ n ∈ Finset.range N, restricted i (n+1) n := by
  simp only [down,map_sum,restricted_adjoint]

theorem bands_commute (h : i ≠ j) (N M : ℕ) (a b c d : ℕ → ℕ) :
    Commute (∑ n ∈ Finset.range N, restricted i (a n) (b n))
      (∑ m ∈ Finset.range M, restricted j (c m) (d m)) := by
  unfold Commute SemiconjBy
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => (restricted_commute h _ _ _ _).eq

theorem down_commute (h : i ≠ j) (N M : ℕ) :
    Commute (down i N) (down j M).adjoint := by
  rw [down_adjoint]
  exact bands_commute h N M id Nat.succ Nat.succ id

theorem down_pairwise (h : i ≠ j) (N M : ℕ) :
    Commute (down i N) (down j M) := bands_commute h N M id Nat.succ id Nat.succ

#print axioms restricted_adjoint
#print axioms restricted_mul
#print axioms restricted_commute
#print axioms down_adjoint
#print axioms down_commute
#print axioms down_pairwise

end ADM.Quantum.Osgood.Pair
