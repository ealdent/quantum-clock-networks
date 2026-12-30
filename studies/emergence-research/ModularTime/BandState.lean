import ModularTime.BandGenerator
noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest

namespace Band

def extend (μ : Measure ℝ) (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (p^2) • Measure.dirac (0:ℝ) + μ

variable {μ : Measure ℝ} {p : ℝ} {ν : Measure ℝ}

instance extend_finite [IsFiniteMeasure μ] : IsFiniteMeasure (extend μ p) := by
  unfold extend
  haveI := scale_finite (p^2) (Measure.dirac (0:ℝ))
  infer_instance

theorem extend_band (b : InBand μ) (p : ℝ) : InBand (extend μ p) := by
  refine ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure ?_ _,b⟩
  rw [ae_dirac_eq]
  exact show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩

theorem extend_int {f : ℝ → ℂ} (h : Integrable f μ) (p : ℝ) :
    ∫ x, f x ∂extend μ p = (p:ℂ)^2*f 0 + ∫ x, f x ∂μ := by
  have g : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  rw [extend,integral_add_measure (g.smul_measure ENNReal.ofReal_ne_top) h,
    integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (sq_nonneg _),
    Complex.real_smul,Complex.ofReal_pow]

variable [IsFiniteMeasure ν] [IsFiniteMeasure μ]

def flat (ν : Measure ℝ) [IsFiniteMeasure ν] : Space ν := (memLp_const 1).toLp _

def atom (p : ℝ) := ({0} : Set ℝ).indicator (fun _ => (p:ℂ)⁻¹)

def ground (ν : Measure ℝ) [IsFiniteMeasure ν] (p : ℝ) : Space ν :=
  (MemLp.indicator (measurableSet_singleton (0:ℝ)) (memLp_const (p:ℂ)⁻¹)).toLp _

theorem flat_crd : ∀ᵐ x ∂ν, flat ν x = 1 :=
  (memLp_const (μ := ν) (p := 2) (1:ℂ)).coeFn_toLp

theorem ground_crd : ∀ᵐ x ∂ν, ground ν p x = atom p x :=
  (MemLp.indicator (measurableSet_singleton (0:ℝ))
    (memLp_const (μ := ν) (p := 2) (p:ℂ)⁻¹)).coeFn_toLp

theorem atom_on (p : ℝ) : atom p 0 = (p:ℂ)⁻¹ := by simp [atom]
theorem atom_off (p : ℝ) {x : ℝ} (h : x ≠ 0) : atom p x = 0 := by simp [atom,h]

theorem fixed (t : ℝ) (p : ℝ) : flow ν t (ground ν p) = ground ν p := by
  apply Lp.ext
  filter_upwards [flow_apply t (ground ν p),ground_crd (ν := ν) (p := p)] with x b d
  rw [b,d]
  by_cases e : x = 0
  · simp [phase,e]
  rw [atom_off p e,mul_zero]

theorem rest (b : InBand ν) (p : ℝ) : energy b (ground ν p) = 0 := by
  apply Lp.ext
  filter_upwards [energy_apply b (ground ν p),ground_crd (ν := ν) (p := p),
    Lp.coeFn_zero ℂ 2 ν] with x a c d
  rw [a,c,d,Pi.zero_apply]
  by_cases e : x = 0
  · simp [e]
  rw [atom_off p e,mul_zero]

theorem simple (b : InBand ν) (h : 0 < p) (v : Space ν) (e : energy b v = 0) :
    ∃ c : ℂ, v = c • ground ν p := by
  let c := v 0 * (p:ℂ)
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [energy_apply b v,ground_crd (ν := ν) (p := p),
    Lp.coeFn_zero ℂ 2 ν,Lp.coeFn_smul c (ground ν p)] with x a d y z
  rw [z,Pi.smul_apply,d,smul_eq_mul]
  by_cases l : x = 0
  · rw [l,atom_on,show c = v 0 * p from rfl,mul_assoc,
      mul_inv_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast h.ne'),mul_one]
  rw [e,y,Pi.zero_apply] at a
  rw [atom_off p l,mul_zero]
  exact (mul_eq_zero.mp a.symm).resolve_left (by exact_mod_cast l)

omit [IsFiniteMeasure μ] in
theorem vanish {f : ℝ → ℂ} (d : ∀ᵐ x ∂μ, x ≠ 0) (h : ∀ x ≠ 0, f x = 0) (p : ℝ) :
    ∫ x, f x ∂extend μ p = (p:ℂ)^2*f 0 := by
  have y : f =ᵐ[μ] fun _ => 0 := d.mono h
  rw [extend_int ((integrable_congr y).mpr (integrable_zero _ _ _)),
    integral_congr_ae y,integral_zero,add_zero]

theorem ground_norm (d : ∀ᵐ x ∂μ, x ≠ 0) (h : 0 < p) :
    ‖ground (extend μ p) p‖ = 1 := by
  have k : ⟪ground (extend μ p) p,ground (extend μ p) p⟫_ℂ = 1 := by
    rw [L2.inner_def]
    refine (integral_congr_ae (g := fun x => atom p x * conj (atom p x)) ?_).trans ?_
    · filter_upwards [ground_crd (ν := extend μ p) (p := p)] with x hx
      rw [hx,RCLike.inner_apply]
    rw [vanish d (by intro x hx; simp [atom_off p hx]),atom_on,map_inv₀,Complex.conj_ofReal]
    have pn : (p:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
  have g := inner_self_eq_norm_sq (𝕜 := ℂ) (ground (extend μ p) p)
  rw [k,RCLike.one_re] at g
  nlinarith [norm_nonneg (ground (extend μ p) p)]

theorem overlap (d : ∀ᵐ x ∂μ, x ≠ 0) (h : 0 < p) :
    ⟪flat (extend μ p),ground (extend μ p) p⟫_ℂ = p := by
  rw [L2.inner_def]
  refine (integral_congr_ae (g := atom p) ?_).trans ?_
  · filter_upwards [ground_crd (ν := extend μ p) (p := p),flat_crd (ν := extend μ p)] with x a b
    rw [a,b,RCLike.inner_apply,map_one,mul_one]
  rw [vanish d (fun _ hx => atom_off p hx),atom_on]
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

end Band
end ModularTime.Alarm

