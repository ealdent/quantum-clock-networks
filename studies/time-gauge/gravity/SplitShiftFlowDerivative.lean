import SplitShiftFlowBase

/-! Ordinary directional derivatives in all metric slots at once. -/
noncomputable section
namespace ADM.Split.ShiftFlow
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

open SplitWick

def metricDir (h : Slot → Cell n → ℝ) : Raw n := fun b =>
  if b.2.2 then 0 else h b.2.1 b.1

private def velocity (P : Chart n Slot) (z : Raw n) : Raw n →ₗ[ℝ] ℝ where
  toFun v := (traced v P).eval z
  map_add' v w := by
    simp only [traced, Block.eval_collect, Block.eval_scale, eval_per, Block.eval_atom,
      slots_index, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  map_smul' c v := by
    simp only [traced, Block.eval_collect, Block.eval_scale, eval_per, Block.eval_atom,
      slots_index, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem velocity_at (P : Chart n Slot) (z v : Raw n) :
    HasDerivAt (fun t => P.eval (line z v t)) (velocity P z v) 0 := by
  have he := at_line z v P 0
  rw [show line z v 0 = z by funext b; simp [line]] at he
  exact he

private theorem velocity_coord (P : Chart n Slot) (z : Raw n) (a : Addr n Slot) :
    velocity P z (hit a) = coord P.eval a z :=
  (velocity_at P z (hit a)).deriv.symm

theorem metricDir_eq (h : Slot → Cell n → ℝ) :
    metricDir h = ∑ x, ∑ a, h a x • hit (x,a,false) := by
  funext b
  obtain ⟨x, a, w⟩ := b
  cases w <;> simp [metricDir, hit, Finset.sum_apply, ite_and]

theorem metric_deriv (e : E) (z : Raw n) (h : Slot → Cell n → ℝ) :
    HasDerivAt (fun t => e.grid n (line z (metricDir h) t))
      (∑ x, ∑ a, coord (e.grid n) (x,a,false) z * h a x) 0 := by
  have hs : velocity (grid n e) z (metricDir h) =
      ∑ x, ∑ a, coord (e.grid n) (x,a,false) z * h a x := by
    rw [metricDir_eq]
    simp only [map_sum, map_smul, smul_eq_mul, velocity_coord, eval_grid]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have hd := velocity_at (grid n e) z (metricDir h)
  rw [hs, eval_grid] at hd
  exact hd

/-- The finite Poisson bracket is the antisymmetrized change of the two grid
functionals along their conjugate momentum derivatives. -/
theorem poisson_deriv (e g : E) (z : Raw n) (h k : Slot → Cell n → ℝ)
    (A B : ℝ)
    (he : ∀ x a, count n * coord (e.grid n) (x,a,true) z = h a x)
    (hg : ∀ x a, count n * coord (g.grid n) (x,a,true) z = k a x)
    (hA : HasDerivAt (fun t => e.grid n (line z (metricDir k) t)) A 0)
    (hB : HasDerivAt (fun t => g.grid n (line z (metricDir h) t)) B 0) :
    poisson (e.grid n) (g.grid n) z = A - B := by
  rw [hA.unique (metric_deriv e z k), hB.unique (metric_deriv g z h), poisson]
  simp only [← sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  rw [mul_sub, mul_left_comm (count n), hg, ← mul_assoc (count n), he, mul_comm (h a x)]

#print axioms metricDir
#print axioms metricDir_eq
#print axioms metric_deriv
#print axioms poisson_deriv
end ADM.Split.ShiftFlow
