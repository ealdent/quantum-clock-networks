import SliceLinearReturn

/-! # Upgrade every finite Hölder bound to a linear bound via return probabilities -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}
variable {B : Submodule ℝ (Row ι)}

def Isolates (R : Set (Row ι)) :=
  ∀ i, ∃ x ∈ Controlled R 0, (∀ j, x (j,j) = 0) ∧ ∀ j, i ≠ j → 1 ≤ pairSum x i j

def ProductBound (R : Set (Row ι)) (k : ℕ) :=
  ∀ i j, i ≠ j → pick i j ∈ Controlled R k

/-- The quadratic remainder cancels one square-root loss at a time. -/
theorem Isolates.improve (hi : Isolates R) (hb : ProductBound R (k+1)) : ProductBound R k := by
  classical
  unfold Isolates at hi
  choose w hw hw₀ hw₁ using hi
  obtain ⟨A,hA,ha⟩ := uniform (R:=R) (k:=k) Finset.univ w
    (fun i _ => raise_le (Nat.zero_le k) (hw i))
  obtain ⟨C,hC,hc⟩ := bound_pairs (fun i j : ι => i ≠ j) hb
  let K := ∑ i, rowCost (w i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => rowCost_nonneg _
  have hu (i : ι) : rowCost (w i) ≤ K :=
    Finset.single_le_sum (f:=fun j => rowCost (w j)) (fun j _ => rowCost_nonneg _) (Finset.mem_univ i)
  have hL : 0 < A + K * C^2 := by positivity
  intro i j hij
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := by
    haveI : Nonempty ι := ⟨i⟩
    unfold n
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  refine ⟨3*n*(A+K*C^2),by positivity,?_⟩
  intro D t ht ht' hf
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hst : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht'
  have hh : Fits R D (cost (k+1) (Real.sqrt t)) := by
    rwa [cost_step,Real.sq_sqrt ht.le]
  have hr := hc D _ hs hst hh
  rw [action_pick,mul_assoc (3*n)]
  refine D.linear_leak (mul_pos hL ht).le ?_ i j hij
  intro u v huv
  refine (return_le D (w u) (hw₀ u) (hw₁ u) huv).trans ?_
  refine (returns_norm D (mul_pos hC hs).le hr _ (hw₀ u) u).trans ?_
  rw [mul_pow,Real.sq_sqrt ht.le,add_mul,mul_assoc K]
  exact add_le_add (ha D t ht ht' hf u (Finset.mem_univ _))
    (mul_le_mul_of_nonneg_right (hu _) (by positivity))

theorem Isolates.linear (hi : Isolates R) (hb : ProductBound R k) : ProductBound R 0 := by
  induction k with
  | zero => exact hb
  | succ k ih => exact ih (hi.improve hb)
#print axioms Isolates.improve
#print axioms Isolates.linear

end Accuracy

end ADM.Slice
