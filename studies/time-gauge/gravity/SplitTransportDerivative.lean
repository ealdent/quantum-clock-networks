import SplitTransportBase

/-! Ordinary directional derivatives of a compiled grid expression. -/
noncomputable section
namespace ADM.Split.Transport
open SplitLimit TorusSpace Finset SplitADM Repeat
open Three (metricAt)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

private theorem tangent_sum {ι : Type} [Fintype ι] [DecidableEq ι] (z v : ι → ℝ) (l : List ι) :
    tangent z v l = ∑ a : ι, tangent z (hit a) l * v a := by
  induction l with
  | nil => simp [tangent]
  | cons a l ih =>
    have hs : (∑ b : ι, hit b a * (mono z l * v b)) = v a * mono z l := by
      simp [hit, mul_comm]
    simp only [tangent_cons, add_mul, sum_add_distrib, hs, ih, Finset.mul_sum, mul_assoc]

theorem directional {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : Form κ) (z v : Config n κ) :
    HasDerivAt (fun t => e.grid n (line z v t))
      (∑ a : Addr n κ, coord (e.grid n) a z * v a) 0 := by
  rw [← eval_grid]
  let P := grid n e
  have he : (∑ a : Addr n κ, coord P.eval a z * v a) =
      ∑ i ∈ P.terms, P.c i * tangent z v (P.w i) := by
    simp only [coord_block, tangent_sum z v, sum_mul, Finset.mul_sum, mul_assoc]
    rw [sum_comm]
  rw [he]
  exact HasDerivAt.fun_sum (A := fun i t => P.c i * mono (line z v t) (P.w i))
    (fun i _ => (mono_derivative z v (P.w i)).const_mul (P.c i))

theorem directional_slots (e : E) (z v : Raw n) :
    HasDerivAt (fun t => e.grid n (line z v t))
      (∑ s, ∑ a, (coord (e.grid n) (s,a,true) z * v (s,a,true) +
        coord (e.grid n) (s,a,false) z * v (s,a,false))) 0 := by
  have hd := directional e z v
  simpa only [Addr, Fintype.sum_prod_type, Fintype.sum_bool] using hd

#print axioms directional
#print axioms directional_slots
end ADM.Split.Transport
