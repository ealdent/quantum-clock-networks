import EinsteinKineticPure

/-! Arbitrary smooth shift profiles starting at second order.
The background couples to an exact divergence, and the remaining
cubic coupling is orthogonal to a transverse velocity. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def VecJet (X : ℝ → Vec R) (x : Vec R) : Prop :=
  ∀ i, JetVariation (fun t => X t i) (x i)

theorem lie_jet {X : ℝ → Vec R} {x : Vec R} {P : ℝ → Tensor R} {p : Tensor R}
    (hx : VecJet X x) (hp : MatJet P p) :
    MatJet (fun t => lie chart (X t) (P t)) (lie chart x (P 0) + lie chart (X 0) p) := by
  intro i j
  simp only [lie,Pi.add_apply,← sum_add_distrib]
  apply jet_sum
  intro l
  convert (((hx l).mul ((hp i j).d l)).add ((hp l j).mul ((hx l).d i))).add
    ((hp i l).mul ((hx l).d j)) using 1
  ring

theorem lie_T (X : Vec R) (q : Tensor R) (t : ℝ) :
    lie chart (T t ^ 2 • X) q = T t ^ 2 • lie chart X q := by
  have e (i : I) (f : R) : chart.d i (T t ^ 2 * f) = T t ^ 2 * chart.d i f := by
    rw [T,← map_pow,← Algebra.smul_def,Derivation.map_smul,Algebra.smul_def]
  funext i j
  simp only [lie,Pi.smul_apply,smul_eq_mul,e,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- Closed-slice volume under a Lie derivative, before the t expansion. -/
theorem shift_integral (z : Q) (X : Vec R) :
    avg ((g z).v * diag (act (g z).b (lie chart X (g z).q))) = 0 := by
  have h : pair (g z).q ((g z).shiftT X) = pair (g z).b (lie chart X (g z).q) := by
    rw [Metric.shiftT,pair_both _ _ _ (g z).sb,pair_comm,both_act,sym_transpose (g z).sb,
      ← act_assoc,(g z).inverse,delta_act]
  have e := (g z).vol_rate X
  rw [Metric.dv,h] at e
  rw [trace_pair _ _ (g z).sb]
  have a : (g z).v * pair (g z).b (lie chart X (g z).q) =
      2 * densityRate chart X (g z).v := by
    rw [← e,← mul_assoc,← mul_assoc,half_spec,one_mul]
  rw [a,two_mul,map_add]
  have y : avg (densityRate chart X (g z).v) = 0 := each_density chart X integral _
  rw [y,zero_add]

theorem spatial_orthogonal {k : Tensor R} (hk : PhysicalTT k) (X : Vec R) :
    avg (diag (act k (lie chart X delta))) = 0 := by
  have e : avg (pair k (jac chart X)) = 0 := by
    have a : avg (chart.div (applyVec k X)) = 0 := total_derivative integral _
    have w : dot (0 : Vec R) X = 0 := by simp [dot]
    rwa [div_apply,hk.transverse,w,zero_add] at a
  rw [trace_pair _ _ hk.symm,lie_eq,flow_delta,zero_add,act_delta,delta_act,pair_add,
    pair_transpose,sym_transpose hk.symm,map_add,e,zero_add]

/-- Mixed-index Lie derivative of the dimensionless spatial metric. -/
def drag (h : Tensor R) (X : ℝ → Vec R) (t : ℝ) :=
  act (g (lift h t)).b (lie chart (X t) (g (lift h t)).q)

@[simp] theorem drag_zero (h : Tensor R) (X : ℝ → Vec R) :
    drag h X 0 = lie chart (X 0) delta := by
  rw [drag,lift_zero,HJ.origin_inverse,flat_q,delta_act]

theorem drag_jet {h : Tensor R} {X : ℝ → Vec R} {x : Vec R}
    (hh : PhysicalTT h) (hx : VecJet X x) : ∃ r, MatJet (drag h X) r :=
  ⟨_,(b_jet hh).mul (lie_jet hx (q_jet hh))⟩

theorem mean_drag {h : Tensor R} {X : ℝ → Vec R} {r : Tensor R}
    (hh : PhysicalTT h) (hd : MatJet (drag h X) r) :
    avg (diag (drag h X 0)) = 0 ∧ avg (diag r) = 0 := by
  have e (t : ℝ) : avg ((g (lift h t)).v * diag (drag h X t)) = 0 :=
    shift_integral (lift h t) (X t)
  refine ⟨?_,?_⟩
  · simpa only [lift_zero,HJ.origin_volume,one_mul] using e 0
  have m := ((v_jet hh).mul hd.trace).base.average
  simp only [zero_mul,zero_add,lift_zero,HJ.origin_volume,one_mul] at m
  have z : HasDerivAt (fun t => avg ((g (lift h t)).v * diag (drag h X t))) 0 (0:ℝ) := by
    simp only [e]
    exact hasDerivAt_const _ _
  exact m.unique z

#print axioms lie_jet
#print axioms shift_integral
#print axioms spatial_orthogonal
#print axioms mean_drag
end ADM.Quantum.EinsteinKinetic
