import GowdyAxialTrace
import GowdyCauchyModes
import GowdyCauchyGradient
import GowdyPairLabels
import GowdyFockContinuity

/-!
# Paired labels for the constant-field areal Cauchy slice

The two real harmonics at k = i + 1 use dx normalization on the circle.
Each oscillator plane has the same √k factor on both scaled coordinates.
-/
noncomputable section
namespace ADM.Gowdy.ArealLabel
open Real Cauchy Weyl UV
open scoped ContDiff
set_option maxHeartbeats 850000

variable {s t : ℝ} {u : ℝ → ℝ}

def pCos (s : ℝ) (u : ℝ → ℝ) (i : ℕ) := (coordinates u).1 i / √(s * freq i)

def pSin (s : ℝ) (u : ℝ → ℝ) (i : ℕ) := (coordinates u).2 i / √(s * freq i)

def label (s : ℝ) (u : ℝ → ℝ) (i : ℕ) : Label := ⟨0,pCos s u i,0,pSin s u i⟩

/-- The paired oscillator coordinates of an arbitrary classical snapshot. -/
def read (s : ℝ) (d : Data) (i : ℕ) : Label :=
  ⟨√(freq i) * scaledQ d s (fun _ => 0) i,
   √(freq i) * scaledV d s (fun _ => 0) i,
   √(freq i) * scaledQ d s (fun _ => -(π/2)) i,
   √(freq i) * scaledV d s (fun _ => -(π/2)) i⟩

theorem fourier_const (θ : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    fourier θ (fun _ => c) i = 0 := by
  have h : (∫ x in 0..2*π, test θ i x) = 0 :=
    Back.harmonic_integral (Nat.succ_pos i) (θ i) _
  rw [fourier,intervalIntegral.integral_mul_const,h,zero_mul]

private theorem velocity (hs : 0 < s) (i : ℕ) (a : ℝ) :
    √(freq i) * (a / √s / freq i) = a / √(s * freq i) := by
  have hi := freq_pos i
  rw [Real.sqrt_mul hs.le]
  field_simp
  rw [Real.sq_sqrt hi.le,mul_comm]

/-- A spatially constant initial field has no nonzero position coefficient. -/
theorem initial (hs : 0 < s) (hu : ContDiff ℝ 1 u) (i : ℕ) :
    read s (AxialTrace.data s hu) i = label s u i := by
  simp only [read,label,pCos,pSin,coordinates,scaledQ,scaledV,AxialTrace.data,
    fourier_const,mul_zero,zero_div,add_zero,velocity hs]

theorem read_flow {d : Data} (hd : d.Circle) (hs : 0 < s) (ht : 0 < t) (i : ℕ) :
    read t (d.flow hs ht) i =
      Label.transfer (Fock.transfer ⟨s,hs⟩ ⟨t,ht⟩ i) (read s d i) := by
  simp only [read,Label.transfer,Fock.transfer,(scaled_flow hd hs ht _ i).1,
    (scaled_flow hd hs ht _ i).2,Step.top,Step.bot]
  congr 1 <;> ring

theorem transfer (hs : 0 < s) (ht : 0 < t) (hu : ContDiff ℝ 1 u)
    (hp : Function.Periodic u (2*π)) (i : ℕ) :
    read t ((AxialTrace.data s hu).flow hs ht) i =
      Label.transfer (Fock.transfer ⟨s,hs⟩ ⟨t,ht⟩ i) (label s u i) := by
  rw [read_flow (AxialTrace.circle s hu hp),initial hs hu]

/-- Evaluate any vacuum development with the given initial trace at area t. -/
theorem development {φ γ : Field} {hu : ContDiff ℝ 1 u}
    (hs : 0 < s) (ht : 0 < t) (h : AxialTrace.Development s hu φ γ) (i : ℕ) :
    read t (snapshot h.field ht) i =
      Label.transfer (Fock.transfer ⟨s,hs⟩ ⟨t,ht⟩ i) (label s u i) := by
  have hp := (h.necessary hs).1.2
  have e := (AxialTrace.unique hs h (AxialTrace.develop hs hu hp)).1
  have eq := (snapshot_trace h.field ht).eq ((AxialTrace.data s hu).flow_trace hs ht) ht e
  rw [eq,transfer hs ht hu hp]

private def angle (b : Bool) : ℕ → ℝ := fun _ => if b then 0 else -(π/2)

private theorem both_orthonormal :
    Orthonormal ℝ (fun i : ℕ × Bool => testLp (quadrature (angle i.2)) i.1) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,b⟩ ⟨j,c⟩
  simp only [testLp,spatial_inner]
  by_cases h : i = j
  · subst j
    have e := Back.harmonic_same (Nat.succ_pos i)
      (quadrature (angle b) i) (quadrature (angle c) i)
    rw [show (∫ x in 0..2*π, test (quadrature (angle b)) i x *
      test (quadrature (angle c)) i x) = _ from e]
    cases b <;> cases c <;> simp [quadrature,angle]
  · rw [if_neg (by simp [h])]
    exact Back.harmonic_orthogonal (Nat.succ_ne_succ.mpr h) _ _ _ _

private theorem derivative (hu : ContDiff ℝ 1 u) (hp : Function.Periodic u (2*π))
    (θ : UV.Tower) (i : ℕ) :
    fourier (quadrature θ) (deriv u) i = -(freq i * fourier θ u i) := by
  have hd := hu.continuous_deriv (by norm_num)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 2*π) (u' := fun x => freq i * test θ i x) (v' := deriv u)
    (test_continuous (quadrature θ) i).continuousOn hu.continuous.continuousOn
    (fun x _ => test_quadrature θ i x)
    (fun x _ => (hu.differentiable le_rfl x).hasDerivAt)
    ((continuous_const.mul (test_continuous θ i)).intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)
  have ep : u (2*π) = u 0 := by simpa using hp 0
  rw [test_periodic,ep,sub_self,zero_sub] at he
  unfold fourier
  rw [he,← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

/-- Bessel's inequality for the derivative, counting both phases together. -/
theorem gradient_bound (hu : ContDiff ℝ 1 u) (hp : Function.Periodic u (2*π))
    (S : Finset ℕ) :
    (∑ i ∈ S, ((freq i * (coordinates u).1 i)^2 + (freq i * (coordinates u).2 i)^2)) ≤
      ∫ x in 0..2*π, (deriv u x)^2 := by
  have h := continuous_L2 (hu.continuous_deriv (by norm_num))
  change MeasureTheory.MemLp (deriv u) 2 spatialMeasure at h
  have e := both_orthonormal.sum_inner_products_le (h.toLp _) (s := S ×ˢ Finset.univ)
  rw [← real_inner_self_eq_norm_sq,spatial_inner] at e
  simp only [Finset.sum_product,Fintype.sum_bool,testLp,spatial_inner,Real.norm_eq_abs,sq_abs] at e
  change (∑ i ∈ S, (fourier (quadrature (angle true)) (deriv u) i ^ 2 +
    fourier (quadrature (angle false)) (deriv u) i ^ 2)) ≤ _ at e
  simp only [derivative hu hp,neg_sq] at e
  simpa only [sq] using e

private theorem weight_le (hs : 0 < s) (i : ℕ) :
    freq i ^ 2 * (pCos s u i ^ 2 + pSin s u i ^ 2) ≤
      ((freq i * (coordinates u).1 i)^2 + (freq i * (coordinates u).2 i)^2) / s := by
  have hi := freq_pos i
  rw [pCos,pSin,div_pow,div_pow,Real.sq_sqrt (mul_pos hs hi).le,← add_div,
    mul_pow,mul_pow,← mul_add]
  have he (a : ℝ) : freq i ^ 2 * (a / (s * freq i)) = freq i * a / s := by field_simp
  rw [he]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (freq_ge i) (by decide : 2 ≠ 0))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) hs.le

/-- Uniform in the retained harmonics, with the explicit derivative energy. -/
theorem momentum_bound (hs : 0 < s) (hu : ContDiff ℝ 1 u)
    (hp : Function.Periodic u (2*π)) (S : Finset ℕ) :
    (∑ i ∈ S, freq i ^ 2 * (pCos s u i ^ 2 + pSin s u i ^ 2)) ≤
      (∫ x in 0..2*π, (deriv u x)^2) / s := by
  refine (Finset.sum_le_sum (s := S) (fun i _ => weight_le (u := u) hs i)).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (gradient_bound hu hp S) hs.le

theorem bounded (hs : 0 < s) (hu : ContDiff ℝ 1 u)
    (hp : Function.Periodic u (2*π)) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ,
      (∑ i ∈ S, freq i ^ 2 * (pCos s u i ^ 2 + pSin s u i ^ 2)) ≤ C := by
  refine ⟨max 1 ((∫ x in 0..2*π, (deriv u x)^2) / s),
    zero_lt_one.trans_le (le_max_left _ _),fun S => ?_⟩
  exact (momentum_bound hs hu hp S).trans (le_max_right _ _)

theorem momentum_summable (hs : 0 < s) (hu : ContDiff ℝ 1 u)
    (hp : Function.Periodic u (2*π)) :
    Summable (fun i => freq i ^ 2 * (pCos s u i ^ 2 + pSin s u i ^ 2)) :=
  summable_of_sum_le (fun _ => mul_nonneg (sq_nonneg _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) (momentum_bound hs hu hp)

#print axioms pCos
#print axioms pSin
#print axioms label
#print axioms read
#print axioms fourier_const
#print axioms initial
#print axioms read_flow
#print axioms transfer
#print axioms development
#print axioms gradient_bound
#print axioms momentum_bound
#print axioms bounded
#print axioms momentum_summable

end ADM.Gowdy.ArealLabel
