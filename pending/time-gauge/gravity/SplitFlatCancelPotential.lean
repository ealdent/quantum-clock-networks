import SplitFlatCancelRules

/-! # First-order cancellation of the actual curvature stencil -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

variable (n : ℕ)

private theorem constant_q (i j : I) : ConstantAtFlat n (q i j) := by
  intro x
  simp only [q,symField,read_mul,read_half,read_add,id_eq,read_letter,diagStep]

private theorem constant_det : ConstantAtFlat n deltaE := by
  intro x
  have h (i j : I) := constant_q n i j x
  simp only [deltaE,read_add,read_minus,read_mul,h]

private theorem constant_cof (i j : I) : ConstantAtFlat n (cofE i j) := by
  intro x
  have h (a b : I) := constant_q n a b x
  fin_cases i <;> fin_cases j <;>
    simp [cofE,read_minus,read_mul,h]

private theorem cancel_dq (r : Radius) (a i j : I) : Cancels n (dq r a i j) := by
  have h (k l : I) : Cancels n (.step (.diff a r) (.field ((k,l),false))) :=
    Cancels.diff (fun _ => rfl) _ _
  exact ((h i j).add (h j i)).half

private theorem cancel_ddq (a b i j : I) : Cancels n (ddq a b i j) := by
  have h (k l : I) : Cancels n
      (.step (.diff a r1) (.step (.diff b r1) (.field ((k,l),false)))) :=
    Cancels.diff (Cancels.diff (fun _ => rfl) _ _).constant _ _
  exact ((h i j).add (h j i)).half

private theorem cancel_first (r : Radius) (l i j : I) : Cancels n (firstE r l i j) :=
  (((cancel_dq n r i l j).add (cancel_dq n r j l i)).sub (cancel_dq n r l i j)).half

private theorem cancel_firstD (a l i j : I) : Cancels n (firstDE a l i j) :=
  (((cancel_ddq n a i l j).add (cancel_ddq n a j l i)).sub (cancel_ddq n a l i j)).half

private theorem cancel_gamma (r : Radius) (k i j : I) : Cancels n (gammaE r k i j) :=
  Cancels.total fun l => (cancel_first n r l i j).mul_left (constant_cof n k l)

private theorem cancel_gammaD (a k i j : I) : Cancels n (gammaDE a k i j) :=
  Cancels.total fun l =>
    (((cancel_firstD n a l i j).mul_left (constant_det n)).sub (Cancels.total fun u =>
      (cancel_gamma n r2 u i j).mul_left (cancel_dq n r1 a l u).constant)).mul_left
      (constant_cof n k l)

private theorem cancel_ricci (i j : I) : Cancels n (ricciE i j) := by
  have tr (k : I) := Cancels.total fun l => cancel_gamma n r1 l k l
  exact Cancels.total fun k =>
    (((cancel_gammaD n k k i j).add ((cancel_gamma n r2 k i j).mul_left (tr k).constant)).sub
      (Cancels.total fun l =>
        (cancel_gamma n r2 l k j).mul_left (cancel_gamma n r1 k i l).constant)).sub
      (cancel_gammaD n i k j k)

theorem potential_cancels : Cancels n potential :=
  (Cancels.zero n).sub (Cancels.total fun i => Cancels.total fun j =>
    (cancel_ricci n i j).mul_left (constant_cof n i j))

theorem potential_site_zero (x : Cell n) : (expand n potential x).eval (diagStep n) = 0 := by
  rw [eval_expand]
  exact (potential_cancels n).value x

theorem potential_zero : ∑ x : Cell n, (expand n potential x).eval (diagStep n) = 0 :=
  sum_eq_zero fun x _ => potential_site_zero n x

theorem potential_linear {n : ℕ} (v : Raw n) :
    ∑ x : Cell n, (traced v (expand n potential x)).eval (diagStep n) = 0 :=
  (potential_cancels n).linear v

#print axioms potential_cancels
#print axioms potential_site_zero
#print axioms potential_zero
#print axioms potential_linear

end ADM.Split.FlatPair
