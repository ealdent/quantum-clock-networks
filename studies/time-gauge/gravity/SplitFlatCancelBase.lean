import SplitFlatPair

/-! # Exact first variations of the finite site expansion -/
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

private theorem start (v : Raw n) : line (diagStep n) v 0 = diagStep n := by
  funext a
  simp [line]

theorem read_minus (x : Raw n) (s : Cell n) (a b : E) :
    read x s (.sub a b) = read x s a - read x s b := rfl

/-- The actual linear coefficient of the expanded block, retaining every occurrence. -/
def firstVariation (v : Raw n) (s : Cell n) (e : E) :=
  (traced v (expand n e s)).eval (diagStep n)

variable (v : Raw n) (s : Cell n) (a b : E)

theorem deriv_site :
    HasDerivAt (fun t => read (line (diagStep n) v t) s a) (firstVariation v s a) 0 := by
  have h := at_line (diagStep n) v (expand n a s) 0
  simp only [start,eval_expand] at h
  exact h

theorem first_add :
    firstVariation v s (.add a b) = firstVariation v s a + firstVariation v s b :=
  (deriv_site v s _).unique ((deriv_site v s a).add (deriv_site v s b))

theorem first_sub :
    firstVariation v s (.sub a b) = firstVariation v s a - firstVariation v s b :=
  (deriv_site v s _).unique ((deriv_site v s a).sub (deriv_site v s b))

theorem first_mul : firstVariation v s (.mul a b) =
    firstVariation v s a * read (diagStep n) s b + read (diagStep n) s a * firstVariation v s b := by
  apply (deriv_site v s _).unique
  simpa only [read_mul,start] using (deriv_site v s a).mul (deriv_site v s b)

theorem first_coeff (f : R) : firstVariation v s (.coeff f) = 0 :=
  (deriv_site v s _).unique (hasDerivAt_const _ (eval (node n s) f))

theorem first_total {α : Type} [Fintype α] (e : α → E) :
    firstVariation v s (.total e) = ∑ i, firstVariation v s (e i) := by
  apply (deriv_site v s _).unique
  simp only [read_total]
  exact HasDerivAt.fun_sum (A := fun i t => read (line (diagStep n) v t) s (e i))
    (fun i _ => deriv_site v s _)

theorem first_diff (r : Radius) (i : I) :
    firstVariation v s (.step (.diff i r) a) =
      (2*r.h n)⁻¹ * (firstVariation v (s + rot n (arm i r n)) a -
        firstVariation v (s + rot n (-arm i r n)) a) := by
  apply (deriv_site v s _).unique
  simp only [read_diff]
  exact ((deriv_site v _ a).sub (deriv_site v _ a)).const_mul _

theorem first_grid :
    (traced v (grid n a)).eval (diagStep n) = (count n)⁻¹ * ∑ x, firstVariation v x a := by
  have hd := at_line (diagStep n) v (grid n a) 0
  rw [start] at hd
  apply hd.unique
  simp only [grid,Block.eval_scale,Block.eval_collect,eval_expand]
  exact (HasDerivAt.fun_sum (A := fun x t => read (line (diagStep n) v t) x a)
    (fun x _ => deriv_site v x a)).const_mul _

#print axioms read_minus
#print axioms firstVariation
#print axioms deriv_site
#print axioms first_add
#print axioms first_sub
#print axioms first_mul
#print axioms first_coeff
#print axioms first_total
#print axioms first_diff
#print axioms first_grid

end ADM.Split.FlatPair
