import GowdyVolumeUVLocalBase

/-! # Strong Jacobi evolution on each normalized ray

The tridiagonal expression is defined by its coefficients. We exhibit
its norm-convergent expansion and the actual Hilbert derivative together,
so that no boundedness assumption on the generator is needed. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

/-- The coefficient at zero has no lowering contribution. -/
def jacobi (w b : ℝ) (x : Oscillator) (j : ℕ) : ℂ :=
  (j:ℂ)/2 * x (j-1) - ((j:ℂ)+1)/2 * x (j+1) -
    Complex.I * (j:ℂ) * (w:ℂ) * (Real.exp b:ℂ) * x j

/-- The Jacobi derivative is a Hilbert vector with the prescribed coefficients. -/
def JacobiAt (w : ℝ) (f : ℝ → Oscillator) (b : ℝ) : Prop :=
  ∃ y : Oscillator, HasDerivAt f y b ∧ ∀ j, y j = jacobi w b (f b) j

variable {w b : ℝ} {f : ℝ → Oscillator}

theorem JacobiAt.coeff (h : JacobiAt w f b) (j : ℕ) :
    HasDerivAt (fun c => f c j) (jacobi w b (f b) j) b := by
  obtain ⟨y,hd,hy⟩ := h
  rw [← hy,← coordinate_apply]
  have he := ((coordinate j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b hd
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun c => (coordinate_apply j (f c)).symm)

theorem JacobiAt.expansion (h : JacobiAt w f b) :
    HasSum (fun j : ℕ => jacobi w b (f b) j • ket j) (deriv f b) := by
  obtain ⟨y,hd,hy⟩ := h
  rw [hd.deriv]
  refine (lp.hasSum_single ENNReal.ofNat_ne_top y).congr_fun ?_
  intro j
  rw [hy,ket,← lp.single_smul,smul_eq_mul,mul_one]

theorem JacobiAt.strong (h : JacobiAt w f b) :
    HasDerivAt f (∑' j : ℕ, jacobi w b (f b) j • ket j) b := by
  rw [h.expansion.tsum_eq]
  obtain ⟨y,hd,_⟩ := h
  rw [hd.deriv]
  exact hd

private theorem admissibility {u v : ℂ} (h : ‖u‖^2 - ‖v‖^2 = 1) :
    u ≠ 0 ∧ ‖v/u‖ < 1 := by
  have hp : 0 < ‖u‖ := by nlinarith only [h,norm_nonneg u,sq_nonneg ‖v‖]
  refine ⟨norm_pos_iff.mp hp,?_⟩
  rw [norm_div,div_lt_one hp]
  nlinarith only [h,hp,norm_nonneg v]

theorem Evolves.squeezed_jacobi {u v : ℝ → ℂ} (h : Evolves w u v)
    (hd : ‖u b‖^2 - ‖v b‖^2 = 1) : JacobiAt w (fun t => squeezed (u t) (v t)) b := by
  obtain ⟨hu,hr⟩ := admissibility hd
  have h1 : HasDerivAt (fun t => (u t)⁻¹) (-((u b)⁻¹ * (v b / u b))/2) b := by
    have he := (hasDerivAt_const b (1 : ℂ)).div (h.du b) hu
    simp only [Pi.div_def,one_div] at he
    refine he.congr_deriv ?_
    field_simp
    ring
  have h2 : HasDerivAt (fun t => v t / u t) ((1 - (v b / u b)^2)/2 -
      Complex.I * (w:ℂ) * (Real.exp b:ℂ) * (v b / u b)) b := by
    refine ((h.dv b).div (h.du b) hu).congr_deriv ?_
    field_simp
    ring
  have h3 := h1.smul ((geometric_deriv hr).scomp b h2)
  refine ⟨_,h3,fun j => ?_⟩
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,geometric_apply hr,geometricPrime_apply hr,jacobi,squeezed_apply hd]
  cases j with
  | zero => simp; ring
  | succ j =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    ring

theorem localOp_ray_jacobi (w a b : ℝ) (z : Labels) :
    JacobiAt w (fun t => localOp w a t (ray z)) b := by
  simp only [localOp_ray]
  exact (transport_evolves w a z.val).squeezed_jacobi (transport_det w a b z)

theorem localOp_ray_coeff_deriv (w a b : ℝ) (z : Labels) (j : ℕ) :
    HasDerivAt (fun t => localOp w a t (ray z) j) (jacobi w b (localOp w a b (ray z)) j) b :=
  (localOp_ray_jacobi w a b z).coeff j

theorem localOp_ray_deriv (w a b : ℝ) (z : Labels) :
    HasDerivAt (fun t => localOp w a t (ray z))
      (∑' j : ℕ, jacobi w b (localOp w a b (ray z)) j • ket j) b :=
  (localOp_ray_jacobi w a b z).strong

#print axioms jacobi
#print axioms JacobiAt
#print axioms JacobiAt.coeff
#print axioms JacobiAt.expansion
#print axioms JacobiAt.strong
#print axioms Evolves.squeezed_jacobi
#print axioms localOp_ray_jacobi
#print axioms localOp_ray_coeff_deriv
#print axioms localOp_ray_deriv

end ADM.Gowdy.VolumeUV
