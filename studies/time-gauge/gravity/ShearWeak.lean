import ShearWeakCurve

/-! # Smooth shear covariance fails already at the first derivative of bounded tests -/
noncomputable section
namespace ADM.Quantum.Shear.Weak
open MeasureTheory Filter
open scoped Topology InnerProductSpace
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 265000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : POVM H) (x : H) (hx : ‖x‖ = 1)

/-- A symmetric probe with the correct first moment for normalized states.
Projection-valued event operators are unnecessary. -/
structure Reads (A : H →ₗ[ℂ] H) (f : Q → ℝ) : Prop where
  symmetric : ∀ v w, ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ
  correct : ∀ v, ‖v‖ = 1 → (⟪v,A v⟫_ℂ).re = ∫ z, f z ∂M.law v

theorem Reads.all_vectors {M : POVM H} {A : H →ₗ[ℂ] H} {f : Q → ℝ} (h : Reads M A f)
    (v : H) : mean M v f = (⟪v,A v⟫_ℂ).re := by
  by_cases hv : v = 0
  · simp [hv,mean,born]
  have hp := norm_pos_iff.mpr hv
  let w := ((‖v‖:ℂ)⁻¹) • v
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  have he := form_scale (matrixForm A) (‖v‖:ℂ) w
  rw [show (‖v‖:ℂ) • w = v from smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') _,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he
  change (⟪v,A v⟫_ℂ).re = ‖v‖^2 * (⟪w,A w⟫_ℂ).re at he
  rw [he,h.correct _ hw,mean,born,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul]

include hx

theorem probe_norm {K : Frequencies} {j : ℕ} {a : ℝ} {A : H →ₗ[ℂ] H}
    (h : Reads M A (probe K j a)) : ‖A x‖^2 ≤ power (M.law x) K j a := by
  have e := observable_bound M x (probe_measurable K j a) (probe_bound K j a)
    A h.symmetric h.all_vectors
  rwa [mean,born_unit M x hx] at e

theorem no_weak_observables :
    ∃ K : Frequencies, ∀ a : ℝ, a ≠ 0 → ¬ ∃ (d : H) (A : ℕ → H →ₗ[ℂ] H),
      (∀ j, Reads M (A j) (probe K j a)) ∧
      (∀ j, comm d (A j x) = (signal (M.law x) K j a : ℂ)) := by
  letI := M.probability x hx
  obtain ⟨K,h⟩ := no_generator (E:=H) (M.law x)
  refine ⟨K,fun a ha ⟨d,A,hr,he⟩ => h a ha ⟨d,fun j => A j x,?_,he⟩⟩
  exact fun j => probe_norm M x hx (hr j)

/-- Uniform over candidate tangent vectors, including vectors chosen
separately for each test. The same K works at every finite norm bound. -/
theorem variation_gap :
    ∃ K : Frequencies, ∀ a B ε : ℝ, ε < |a| → ∀ᶠ j in atTop,
      ∀ d : H, ‖d‖ ≤ B →
        ε < |signal (M.law x) K j a - variation M x d (probe K j a)| := by
  letI := M.probability x hx
  obtain ⟨K,h⟩ := exists_typical (M.law x)
  refine ⟨K,fun a B ε he => ?_⟩
  filter_upwards [h.margin B he] with j hj
  intro d hd
  have e := variation_abs M x d (probe_measurable K j a) (probe_bound K j a)
  rw [Real.norm_eq_abs,mean,born_unit M x hx] at e
  have ht : |variation M x d (probe K j a)| ≤ 2*B*Real.sqrt (power (M.law x) K j a) :=
    e.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) (Real.sqrt_nonneg _))
  have hu := abs_sub_abs_le_abs_sub (signal (M.law x) K j a) (variation M x d (probe K j a))
  linarith

theorem no_povm_tangent :
    ∃ K : Frequencies, ∀ a : ℝ, a ≠ 0 → ¬ ∃ d : H,
      ∀ j, variation M x d (probe K j a) = signal (M.law x) K j a := by
  obtain ⟨K,h⟩ := variation_gap M x hx
  refine ⟨K,fun a ha ⟨d,he⟩ => ?_⟩
  obtain ⟨j,hj⟩ := (h a ‖d‖ 0 (abs_pos.mpr ha)).exists
  have hv := hj d le_rfl
  rw [he,sub_self,abs_zero] at hv
  exact lt_irrefl _ hv

variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- Even equality of first derivatives of the unit-amplitude probes
at one time is impossible for any norm-differentiable state curve.
No equality of finite-time laws or strong continuity hypothesis is used. -/
theorem no_curve :
    ∃ K : Frequencies, ¬ ∃ (c : ℝ → H) (d : H),
      c 0 = x ∧ HasDerivAt c d 0 ∧ (∀ᶠ t in 𝓝 0, ‖c t‖ = 1) ∧
      ∀ j, deriv (fun t => ∫ z, probe K j 1 z ∂M.law (c t)) 0 =
        deriv (fun t => ∫ z, probe K j 1 (pull (sparse K) t z) ∂M.law x) 0 := by
  letI := M.probability x hx
  obtain ⟨K,h⟩ := no_povm_tangent M x hx
  refine ⟨K,fun ⟨c,d,hc,hd,hu,he⟩ => h 1 one_ne_zero ⟨d,fun j => ?_⟩⟩
  have hv := curve_derivative M (probe_measurable K j 1) (probe_bound K j 1) hd
  rw [hc] at hv
  have hv' : HasDerivAt (fun t => ∫ z, probe K j 1 z ∂M.law (c t))
      (variation M x d (probe K j 1)) 0 := by
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [hu] with t ht
    rw [mean,born_unit M _ ht]
  exact hv'.deriv.symm.trans ((he j).trans (signal_derivative K j 1 (M.law x)).deriv)

#print axioms probe_norm
#print axioms no_weak_observables
#print axioms variation_gap
#print axioms no_povm_tangent
#print axioms no_curve
end ADM.Quantum.Shear.Weak
