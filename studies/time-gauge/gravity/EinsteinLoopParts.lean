import EinsteinLoopUniform

/-! # The upper face of a conformal oscillatory integral -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


def modulate (c S : ℝ) (u : ℝ → ℂ) (r : ℝ) := u r * oscillation c S r

def pair (s t c S : ℝ) (u v : ℝ → ℂ) :=
  ordered s t (modulate c S u) (modulate c S v)

/-- This term uses only profiles at equal time. -/
def contact (s t c : ℝ) (u v : ℝ → ℂ) :=
  ∫ r in s..t, conj (u r) * raise c v r

def face (s t c S : ℝ) (u v : ℝ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (contact s t c u v - face s t c S u (step c v) n) / ((S:ℂ)*Complex.I)

variable {s t c S : ℝ} {u v : ℝ → ℂ}

theorem modulate_cont (c S : ℝ) (h : Continuous u) :
    Continuous (modulate c S u) := h.mul (oscillation_cont c S)

theorem modulate_norm (c S : ℝ) (v : ℝ → ℂ) (r : ℝ) :
    ‖modulate c S v r‖ = ‖v r‖ := by rw [modulate,norm_mul,oscillation_norm,mul_one]

theorem partial_parts (h : Bump s t v) (c S r : ℝ) :
    primitive s (modulate c S v) r * ((S:ℂ)*Complex.I) =
      raise c v r * oscillation c S r - primitive s (modulate c S (step c v)) r := by
  have hu := h.raise c
  have hv : Continuous (fun x : ℝ => oscillation c S x * ((S:ℂ)*Complex.I/size c x)) :=
    (oscillation_cont c S).mul (continuous_const.div (size_smooth c).continuous
      (fun x => Complex.ofReal_ne_zero.mpr (size_pos c x).ne'))
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=s) (b:=r) hu.regular.continuous.continuousOn
    (oscillation_cont c S).continuousOn
    (fun x _ => ((contDiff_infty_iff_deriv.mp hu.regular).1 x).hasDerivAt)
    (fun x _ => oscillation_rate c S x)
    (hu.slope.regular.continuous.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  rw [hu.left.eq_of_nhds,Pi.zero_apply,zero_mul,sub_zero] at eq
  unfold primitive modulate step
  rw [← eq,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [raise]
  have := Complex.ofReal_ne_zero.mpr (size_pos c x).ne'
  field_simp

theorem unphase (c S r : ℝ) :
    conj (oscillation c S r) * oscillation c S r = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,oscillation_norm]
  simp

theorem transfer (hu : Bump s t u) (hv : Bump s t v) (c S : ℝ) :
    pair s t c S u v * ((S:ℂ)*Complex.I) =
      contact s t c u v - pair s t c S u (step c v) := by
  have h₁ : Continuous (fun r => conj (u r) * raise c v r) :=
    (continuous_star.comp hu.regular.continuous).mul (hv.raise c).regular.continuous
  have h₂ := ordered_cont s (modulate_cont c S hu.regular.continuous)
    (modulate_cont c S (hv.raise c).slope.regular.continuous)
  change Continuous (fun r => conj (modulate c S u r) * primitive s (modulate c S (step c v)) r) at h₂
  unfold pair ordered contact
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [mul_assoc,partial_parts hv,modulate,map_mul]
  linear_combination (conj (u r) * raise c v r) * unphase c S r

theorem remainder_step (hu : Bump s t u) (hv : Bump s t v) (c : ℝ)
    (hS : 0 < S) (n : ℕ) :
    ‖pair s t c S u v - face s t c S u v (n+1)‖ * S =
      ‖pair s t c S u (step c v) - face s t c S u (step c v) n‖ := by
  have hs : (S:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hS.ne') Complex.I_ne_zero
  have he : ‖(S:ℂ)*Complex.I‖ = S := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,Complex.norm_I,mul_one]
  refine (congrArg (fun y => ‖pair s t c S u v - face s t c S u v (n+1)‖ * y) he.symm).trans ?_
  rw [← norm_mul,sub_mul,face,div_mul_cancel₀ _ hs,transfer hu hv]
  rw [show ∀ a b d : ℂ, a-b-(a-d) = -(b-d) by intros; ring,norm_neg]

#print axioms partial_parts
#print axioms transfer
#print axioms remainder_step
end ADM.Quantum.HJ.TensorCubic.Loop
