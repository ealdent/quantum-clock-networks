import HJSampling
import DustKernel
import HJTilt

/-! # Polynomial volume inversion inside the spatial kernel

A step adds a scalar multiple of the current residual. It never requires
the reciprocal volume to be a polynomial or bounded on configurations.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

def totalV (z : Q) : ℝ := region.calculus.value z metric.v

theorem totalV_pos (z : Q) : 0 < totalV z := volume_positive z

theorem preserves_volume {p : Wave} (hp : p ∈ spatialKernel) :
    mult metric.v p ∈ spatialKernel := by
  apply mem_spatialKernel.mpr
  intro X
  have h := LinearMap.congr_fun (D_volume_mult X) p
  rw [br_apply,mem_spatialKernel.mp hp X,map_zero,sub_zero] at h
  exact h

/-- For constant steps 1/c, this is p/c times the geometric partial sum
with ratio 1−V/c. Variable steps also allow unbounded volume laws. -/
def inverseTrial (a : ℕ → ℝ) (p : Wave) : ℕ → Wave
  | 0 => 0
  | n+1 => inverseTrial a p n +
      (a n : ℂ) • (p - mult metric.v (inverseTrial a p n))

theorem inverseTrial_mem (a : ℕ → ℝ) {p : Wave} (hp : p ∈ spatialKernel) (n : ℕ) :
    inverseTrial a p n ∈ spatialKernel := by
  induction n with
  | zero => exact spatialKernel.zero_mem
  | succ n ih =>
    exact spatialKernel.add_mem ih (spatialKernel.smul_mem _
      (spatialKernel.sub_mem hp (preserves_volume ih)))

def remainder (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - a i * x)

@[simp] theorem remainder_zero (a : ℕ → ℝ) (x : ℝ) : remainder a x 0 = 1 := by
  simp [remainder]

theorem remainder_succ (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    remainder a x (n+1) = remainder a x n * (1 - a n * x) :=
  Finset.prod_range_succ _ _

theorem trial_error (a : ℕ → ℝ) (p : Wave) (n : ℕ) (z : Q) :
    (p - mult metric.v (inverseTrial a p n)).val z =
      (remainder a (totalV z) n : ℂ) * p.val z := by
  induction n with
  | zero => simp [inverseTrial]
  | succ n ih =>
    rw [remainder_succ,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_mul,mul_right_comm,← ih,inverseTrial]
    simp only [map_add,map_smul,Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mult_apply,totalV]
    ring

theorem trial_error_sq (a : ℕ → ℝ) (p : Wave) (n : ℕ) (z : Q) :
    ‖(p - mult metric.v (inverseTrial a p n)).val z‖^2 =
      (remainder a (totalV z) n)^2 * ‖p.val z‖^2 := by
  rw [trial_error,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

/-- The scalar error and an integrable bound on its squared amplitude
are sufficient. Both hypotheses need hold only almost everywhere. -/
theorem tendsto_volume_trial (p : Wave) (a : ℕ → ℝ) (B : Ω → ℝ)
    (hi : Integrable B μ)
    (he : ∀ᵐ w ∂μ, ∀ n, (remainder a (totalV (s.q w)) n)^2 * ‖p.val (s.q w)‖^2 ≤ B w)
    (ht : ∀ᵐ w ∂μ, Tendsto (remainder a (totalV (s.q w))) atTop (𝓝 0)) :
    Tendsto (fun n => s.embed (mult metric.v (inverseTrial a p n))) atTop (𝓝 (s.embed p)) := by
  let F := fun n => p - mult metric.v (inverseTrial a p n)
  have h : Tendsto (fun n => ∫ w, ‖(F n).val (s.q w)‖^2 ∂μ) atTop
      (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun n => (s.mem (F n)).1.norm.pow 2) hi ?_ ?_
    · intro n
      filter_upwards [he] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (trial_error_sq a p n _).le.trans (hw n)
    · filter_upwards [ht] with w hw
      simp only [F,trial_error_sq]
      simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using
        (hw.pow 2).mul_const (‖p.val (s.q w)‖^2)
  simp only [integral_zero,← s.embed_norm_sq,F,map_sub] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,norm_sub_rev (s.embed p)] using h.sqrt

/-- Density of the image of the volume operator on the sampled
spatial polynomials. This makes no assumption about any Hamiltonian. -/
def VolumeDense : Prop :=
  ∀ p ∈ spatialKernel, ∃ F : ℕ → Wave, (∀ n, F n ∈ spatialKernel) ∧
    Tendsto (fun n => s.embed (mult metric.v (F n))) atTop (𝓝 (s.embed p))

def VolumeBound : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᵐ w ∂μ, region.calculus.value (s.q w) metric.v ≤ c

theorem bounded_volume_dense (hb : s.VolumeBound) : s.VolumeDense := by
  obtain ⟨c,hc,he⟩ := hb
  intro p hp
  let a := fun _ : ℕ => c⁻¹
  refine ⟨inverseTrial a p,inverseTrial_mem a hp,?_⟩
  have h (z : Q) (hz : totalV z ≤ c) : 0 ≤ 1-c⁻¹*totalV z ∧ 1-c⁻¹*totalV z < 1 := by
    exact ⟨sub_nonneg.mpr ((inv_mul_le_iff₀ hc).mpr (by rwa [mul_one])),
      sub_lt_self _ (mul_pos (inv_pos.mpr hc) (totalV_pos z))⟩
  refine s.tendsto_volume_trial p a (fun w => ‖p.val (s.q w)‖^2)
    ((memLp_two_iff_integrable_sq_norm (s.mem p).1).mp (s.mem p)) ?_ ?_
  · filter_upwards [he] with w hw
    intro n
    obtain ⟨h₁,h₂⟩ := h _ hw
    simp only [remainder,a,Finset.prod_const,Finset.card_range]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg h₁ _)
      (pow_le_one₀ h₁ h₂.le))
  · filter_upwards [he] with w hw
    obtain ⟨h₁,h₂⟩ := h _ hw
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).congr' ?_
    exact Eventually.of_forall fun n => by
      simp only [remainder,a,Finset.prod_const,Finset.card_range]

#print axioms preserves_volume
#print axioms inverseTrial_mem
#print axioms trial_error
#print axioms trial_error_sq
#print axioms tendsto_volume_trial
#print axioms bounded_volume_dense
end ADM.Quantum.HJ.Oscillation.Sampling
