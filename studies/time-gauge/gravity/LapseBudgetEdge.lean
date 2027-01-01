import LapseBudgetSum

/-! # A summable remainder in the locality, base and bracket bounds -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}

/-- A critical bulk contribution and an arbitrary summable remainder.
    The same bound is used as a convenient majorant of all three costs. -/
structure Allowance (s : Array 3 E) (f : Mode → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  pos : ∀ k, 0 ≤ f k
  sum : Summable f
  back : ∀ k, weight (height k)*power (s.back k) ≤ A*cost (height k)+f k
  localError : ∀ k i, weight (height k)*height k^2*s.defect k i ≤ A*cost (height k)+f k
  spatial : ∀ k i, weight (height k)*height k*s.skew k i ≤ A*cost (height k)+f k

theorem Allowance.edge (h : Allowance s f A) (k : Mode) (i : Axis) :
    share (next k i) i * sink (next k i) (power (s.unit (next k i))) ≤
      route k i * source k (power (s.unit k)) + 24 * (A*cost (height k)+f k) := by
  refine (absorb_next k i (power_nonneg _)).trans ?_
  let r := height k
  have hp := weight_pos (height_pos k)
  have hf := flux_bound (s.unit (next k i)) (s.unit k) (s.up k i) (s.down k i) (2*r)
  have he := mul_le_mul_of_nonneg_left hf hp.le
  have hw : (8*r-1)*weight r*power (s.unit (next k i)) ≤
      source k (power (s.unit k)) + 24 * (A*cost r+f k) := by
    have hs := h.spatial k i
    have hd := h.localError k i
    unfold Array.skew at hs
    unfold Array.defect at hd
    unfold source
    unfold r at *
    linarith only [he,hs,hd]
  have ht := mul_le_mul_of_nonneg_left hw (route_interval k i).1
  rw [mul_add] at ht
  have hj := cost_pos (height_pos k)
  exact ht.trans (add_le_add le_rfl (mul_le_of_le_one_left
    (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg h.nonneg hj.le) (h.pos k)))
    (route_interval k i).2))

theorem Allowance.upper (h : Allowance s f A) (n : ℕ) :
    14 * (∑ k ∈ cube n, weight (height k)*power (s.unit k)) ≤
    sink 0 (power (s.unit 0)) + 72 * (A*(∑ k ∈ cube n, cost (height k))+∑ k ∈ cube n, f k) := by
  refine (control n (U:=fun k => power (s.unit k)) (e:=fun k _ => 24*(A*cost (height k)+f k))
    (fun _ => power_nonneg _) h.edge).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_add_distrib]
  push_cast
  ring
#print axioms Allowance.edge
#print axioms Allowance.upper

end ADM.LapseShell.Budget
