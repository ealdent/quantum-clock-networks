import YamabeClock

/-! Explicit witnesses and histories on the flat torus conformal class.
No assumption of global Yamabe existence appears here. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (logField run orbit rate MovingAt exp_pos orbit_generated)

theorem flat_volume (φ : R) : (g (flat φ)).v = 1 := by
  apply eval_ext
  intro x
  change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
  simp [det,delta]

theorem flat_scalar (φ : R) : (g (flat φ)).ric = 0 := by
  have h : (g (flat φ)).G = 0 := by
    change levi chart delta (g (flat φ)).b = 0
    funext i j k
    simp [levi,firstKind,delta,apply_ite]
  have e : ricci chart (g (flat φ)).G = 0 := by
    rw [h]
    funext i j
    simp [ricci,jac,dT,trace,diag,slice,zero_act,Finset.sum_apply]
  rw [Metric.ric,e,pair_zero]

theorem flat_unit (φ : R) : UnitMetric (flat φ) 0 :=
  ⟨by rw [flat_volume,avg_one],by rw [flat_scalar,map_zero],le_rfl⟩

theorem flat_admits (φ : R) : Admits (flat φ) := (flat_unit φ).admits

theorem flat_reference (φ : R) : reference (flat φ) = 1 := by
  rw [reference_eq (flat_unit φ) (Related.refl _)]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (ShapeTime.sigma_square (flat φ))
  rw [flat_volume,map_pow,map_one] at e
  rw [map_one]
  exact (sq_eq_sq₀ (ShapeTime.sigma_pos _ _).le zero_le_one).mp (by rw [e,one_pow])

theorem flat_clock (r : ℝ) (φ : R) : clock r (flat φ) = 0 := clock_zero (flat_unit _) r

theorem explicit_flat {z : Q} {f : R} (hf : Positive f) (h : (g z).q = f • delta) (r : ℝ) :
    Admits z ∧ reference z = 1 ∧ clock r z = (3/(4*r)) • logField f := by
  have e : (g z).q = f • (g (flat 0)).q := h
  exact ⟨(related_scale hf e).admits (flat_admits _),by
    rw [reference_shape (flat_admits _) hf e,flat_reference],by
    rw [clock_shape r (flat_admits _) hf e,flat_clock,zero_add]⟩

theorem realize_flat {c : ℝ} (hc : c ≠ 0) (φ T N : R) :
    ∃ Z : ℝ → Q, ∀ t : ℝ, MovingAt Z c N 0 t ∧ phi (Z t) = φ ∧ Admits (Z t) ∧
      reference (Z t) = 1 ∧ clock (rate c) (Z t) = T + t • N := by
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  let z := run (rate c) (flat φ) T
  have hz := run_admits (flat_admits φ) (rate c) T
  refine ⟨orbit c z N,fun t => ⟨orbit_generated c z N t,rfl,run_admits hz _ _,?_,?_⟩⟩
  · rw [orbit,reference_run hz,reference_run (flat_admits φ),flat_reference]
  · rw [orbit,run_clock hr hz,run_clock hr (flat_admits φ),flat_clock,zero_add]

#print axioms flat_unit
#print axioms explicit_flat
#print axioms realize_flat
end ADM.Quantum.Yamabe
