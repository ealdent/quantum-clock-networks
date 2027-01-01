import GowdyVolumeUVSectionDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Exact weighted differentiability criterion for an oscillator section

A strong derivative determines the fibre derivatives on a single common
sequence of secants. For the converse, placing the momentum factor on the
scalar packet gives a uniform bound on the rescaled fibre increments.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVWeighted
open Filter MeasureTheory History Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 750000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : ℝ → ℝ → E} {x : ℝ → Kin E} {f : Weyl.H} {a C : ℝ} {v : E}

/-- Identifying a derivative already known to exist needs no domination. -/
theorem section_identify {V : ℝ → E}
    (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, HasDerivAt (fun b => F b k) (V k) a)
    (h : DifferentiableAt ℝ x a) : ∀ᵐ k : ℝ, deriv x a k = f k • V k := by
  have hs := hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  obtain ⟨u,hu,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae'
  have he : ∀ᵐ k : ℝ, ∀ n : ℕ,
      slope x a (u n) k = f k • slope (fun b => F b k) a (u n) := by
    refine ae_all_iff.mpr fun n => ?_
    simp only [slope_def_module]
    filter_upwards [Lp.coeFn_smul (u n-a)⁻¹ (x (u n)-x a),Lp.coeFn_sub (x (u n)) (x a),
      hx (u n),hx a] with k h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,← smul_sub,smul_comm]
  filter_upwards [hd,hl,he] with k hk ht h₀
  have hp := (hasDerivAt_iff_tendsto_slope.mp hk).comp hu
  exact tendsto_nhds_unique (ht.congr h₀) (tendsto_const_nhds.smul hp)

theorem weighted_identify
    (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, HasDerivAt (fun b => F b k) ((k:ℂ) • v) a)
    (h : DifferentiableAt ℝ x a) :
    ∀ᵐ k : ℝ, deriv x a k = ((k:ℂ) * f k) • v := by
  filter_upwards [section_identify (V := fun k => (k:ℂ) • v) hx hd h] with k hk
  rw [hk,smul_smul,mul_comm]

theorem weighted_differentiable
    (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (hb : ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, ‖F b k - F a k‖ ≤ C * |k| * |b-a|)
    (hm : MemLp (fun k : ℝ => (k:ℂ) * f k) 2 volume) :
    DifferentiableAt ℝ x a := by
  have h₀ : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  refine VolumeUVSectionDeriv.differentiate (f := hm.toLp _)
    (F := fun b k => (k:ℂ)⁻¹ • F b k) (C := C) ?_ ?_ ?_
  · intro b
    filter_upwards [h₀,hx b,hm.coeFn_toLp] with k hk h₁ h₂
    rw [h₁,h₂,smul_smul,mul_comm (k:ℂ),mul_assoc,mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hk),mul_one]
  · filter_upwards [hd] with k hk
    exact (hk.hasDerivAt.fun_const_smul (k:ℂ)⁻¹).differentiableAt
  intro b ht
  filter_upwards [h₀,hb b ht] with k hk h₁
  intro _
  rw [← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_mul_eq_div]
  exact (div_le_iff₀ (abs_pos.mpr hk)).mpr (h₁.trans_eq (by ring))

theorem weighted_iff (hv : v ≠ 0)
    (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, HasDerivAt (fun b => F b k) ((k:ℂ) • v) a)
    (hb : ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, ‖F b k - F a k‖ ≤ C * |k| * |b-a|) :
    DifferentiableAt ℝ x a ↔ MemLp (fun k : ℝ => (k:ℂ) * f k) 2 volume := by
  refine ⟨fun h => ?_,weighted_differentiable hx (hd.mono fun _ hk => hk.differentiableAt) hb⟩
  refine (Lp.memLp (deriv x a)).of_le_mul (c := ‖v‖⁻¹)
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [weighted_identify hx hd h] with k hk
  rw [hk,norm_smul,mul_comm _ ‖v‖,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]

#print axioms section_identify
#print axioms weighted_identify
#print axioms weighted_differentiable
#print axioms weighted_iff

end ADM.Gowdy.VolumeUVWeighted
