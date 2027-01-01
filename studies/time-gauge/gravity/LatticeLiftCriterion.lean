import LatticeLiftConstraints

/-! # The sharp all-orders criterion on the finite TT tangent data

Necessity tests the actual second-order momentum constraint. It makes
no Fourier or orthogonality assumption on the proposed correction. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data charge axisShift)

theorem delta_mean (P : Tensor R) (j : I) : avg (flux delta P j) = 0 := by
  rw [flux_mean,dT_delta,pair_zero,map_zero]

theorem shift_axis {h : Tensor R} (hh : Transverse h) (c : ℝ)
    (P : ℝ → Tensor R) (hs : ∀ t, Sym (P t)) (j : I) :
    ∀ᶠ t in 𝓝 (0:ℝ), shiftConstraint h c t (P t) (hs t) (axisShift j) =
      t * avg (flux h (P t) j) := by
  filter_upwards [path_q hh.sym] with t ht
  rw [momentum_eq]
  have e (Y : Vec R) : dot (axisShift j) Y = Y j := by
    simp [dot,axisShift,Positivity.axisShift,ite_mul]
  rw [e,ht,flux_left,flux_scale_left,map_add,delta_mean,zero_add,map_smul,smul_eq_mul]

variable {S : Finset Site} {x p : Data} {c : ℝ} {A : ℕ → Tensor R}

theorem quadratic_charge (ha : A 0 = metricField S p)
    (hs : ∀ t, Sym (partialSum A 1 t)) (j : I) (x : Data) (c : ℝ) :
    Tendsto (fun t => shiftConstraint (metricField S x) c t (partialSum A 1 t) (hs t)
      (axisShift j) / t^2) (𝓝[≠] 0) (𝓝 (charge S x p j)) := by
  let z := avg (flux (metricField S x) (A 1) j)
  have hi : Tendsto (fun t : ℝ => charge S x p j + t * z) (𝓝 0) (𝓝 (charge S x p j)) := by
    simpa only [zero_mul,add_zero] using
      (show ContinuousAt (fun t : ℝ => charge S x p j + t * z) 0 by fun_prop).tendsto
  refine (tendsto_nhdsWithin_of_tendsto_nhds hi).congr' ?_
  filter_upwards [(shift_axis (metric_tt S x) c _ hs j).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hn
  have hne : t ≠ 0 := hn
  rw [ht,partial_succ,partial_zero,ha,flux_right,flux_scale_right,flux_scale_right,
    map_add,map_smul,map_smul,charge_mean,smul_eq_mul,smul_eq_mul]
  dsimp only [z]
  field_simp
  ring

/-- No auxiliary condition on means is built into this definition. -/
def SolvesOrders (S : Finset Site) (x p : Data) (c : ℝ) (A : ℕ → Tensor R) : Prop :=
  A 0 = metricField S p ∧
    ∀ n, ∃ hs : ∀ t, Sym (partialSum A n t),
      Vanishes (metricField S x) c n (partialSum A n) hs

theorem Lift.solves (ha : Lift S x p c A) : SolvesOrders S x p c A :=
  ⟨ha.tangent,fun n => ⟨_,(ha.exact_order n).vanishes (metric_tt S x)⟩⟩

theorem second_necessary (ha : A 0 = metricField S p) {hs : ∀ t, Sym (partialSum A 1 t)}
    (hr : Vanishes (metricField S x) c 1 (partialSum A 1) hs) : charge S x p = 0 := by
  funext j
  exact tendsto_nhds_unique (quadratic_charge ha hs j x c) (hr.2 (axisShift j))

theorem SolvesOrders.necessary (ha : SolvesOrders S x p c A) : charge S x p = 0 := by
  obtain ⟨_,hr⟩ := ha.2 1
  exact second_necessary ha.1 hr

/-- One sequence works for all orders and all smooth lapse and shift tests.
All new coefficients can be chosen finite Fourier and TT-orthogonal. -/
theorem all_orders_iff (S : Finset Site) (x p : Data) (hc : c ≠ 0) :
    (∃ A, SolvesOrders S x p c A) ↔ charge S x p = 0 :=
  ⟨fun ⟨_,ha⟩ => ha.necessary,fun hz => ⟨_,(lift hc hz).solves⟩⟩

theorem finite_fourier_iff (S : Finset Site) (x p : Data) (hc : c ≠ 0) :
    (∃ A, SolvesOrders S x p c A ∧ ∀ n, Correction (A (n+1))) ↔ charge S x p = 0 :=
  ⟨fun ⟨_,ha,_⟩ => ha.necessary,fun hz => ⟨_,(lift hc hz).solves,(lift hc hz).correction⟩⟩

#print axioms quadratic_charge
#print axioms second_necessary
#print axioms all_orders_iff
#print axioms finite_fourier_iff
end ADM.Quantum.LatticeLift
