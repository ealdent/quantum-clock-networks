import SliceWeylBandBase

/-! # A real supported test tensor with two transverse Fourier harmonics. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

open MeasureTheory
open WaveSharp (CircleT μ fourier_real)
open AddCircle
open Smear (haar Torus)

def axisTerm (p : Profile δ) (s : ℤ) (i : I) (z : CircleT) : ℂ :=
  if i = 0 then p.spatial z else fourier s z

def stripe (p : Profile δ) (s : ℤ) (x : Torus) := ∏ i, axisTerm p s i (x i)

theorem stripe_eq (p : Profile δ) (s : ℤ) (x : Torus) :
    stripe p s x = p.spatial (x 0) * fourier s (x 1) * fourier s (x 2) := by
  simp [stripe,axisTerm,Fin.prod_univ_three]

theorem stripe_cont (p : Profile δ) (s : ℤ) : Continuous (stripe p s) := by
  rw [funext (stripe_eq p s)]
  have hc (i : I) : Continuous (fun x : Torus => x i) := continuous_apply i
  exact ((p.spatial_continuous.comp (hc 0)).mul
    ((fourier s).continuous.comp (hc 1))).mul ((fourier s).continuous.comp (hc 2))

theorem harmonic (l n : ℤ) :
    (∫ z : CircleT, fourier l z * fourier (-n) z ∂μ) = if n = l then 1 else 0 := by
  simp only [fourier_neg]
  rw [← MeasureTheory.ContinuousMap.inner_toLp μ]
  exact orthonormal_iff_ite.mp (orthonormal_fourier (T:=2*π)) n l

theorem stripe_transform (p : Profile δ) (s : ℤ) (k : Momentum) :
    (∫ x, stripe p s x * ∏ i, fourier (-(k i)) (x i) ∂haar) =
      if k 1 = s ∧ k 2 = s then (p.a (k 0):ℂ) else 0 := by
  simp only [stripe,← Finset.prod_mul_distrib,haar]
  rw [integral_fintype_prod_eq_prod (fun i : Fin 3 => fun z : CircleT =>
    axisTerm p s i z * fourier (-(k i)) z)]
  simp only [Fin.prod_univ_three,axisTerm,↓reduceIte,show (1:I) ≠ 0 from by decide,
    show (2:I) ≠ 0 from by decide,p.recover,harmonic]
  by_cases h1 : k 1 = s <;> by_cases h2 : k 2 = s <;> simp [h1,h2]

def sheet (p : Profile δ) (x : Torus) : ℝ :=
  p.a 1 ^ 2 * (stripe p 1 x + stripe p (-1) x).re

theorem sheet_real (p : Profile δ) (x : Torus) :
    (sheet p x:ℂ) = (p.a 1:ℂ)^2 * (stripe p 1 x + stripe p (-1) x) := by
  have h : stripe p (-1) x = conj (stripe p 1 x) := by
    simp only [stripe_eq,map_mul,p.spatial_conj,fourier_neg]
  rw [sheet,Complex.ofReal_mul,Complex.ofReal_pow,h]
  congr 1
  exact Complex.ext (by simp) (by simp)
theorem sheet_support (p : Profile δ) (x : X) (h : δ < |Real.sin (x 0/2)|) :
    sheet p (fun i => (x i:CircleT)) = 0 := by
  simp [sheet,stripe_eq,p.spatial_support h]

theorem sheet_transform (p : Profile δ) (k : Momentum) :
    (∫ x, (sheet p x:ℂ) * ∏ i, fourier (-(k i)) (x i) ∂haar) =
      if mask k then (area p k:ℂ) else 0 := by
  have hg (s : ℤ) : Integrable
      (fun x => stripe p s x * ∏ i, fourier (-(k i)) (x i)) haar :=
    ((stripe_cont p s).mul (continuous_finset_prod Finset.univ fun (i : I) _ =>
      (fourier (-(k i))).continuous.comp (show Continuous (fun x : Torus => x i) from
        continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [sheet_real,mul_assoc,add_mul,integral_const_mul]
  rw [integral_add (hg 1) (hg (-1)),stripe_transform,stripe_transform]
  by_cases h : mask k
  · rw [if_pos h]
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · simp [h1,h2,area,Fin.prod_univ_three]
      ring
    · simp [h1,h2,area,Fin.prod_univ_three,p.even]
      ring
  · rw [if_neg h,if_neg (mt Or.inl h),if_neg (mt Or.inr h),add_zero,mul_zero]

#print axioms stripe_eq
#print axioms stripe_cont
#print axioms harmonic
#print axioms stripe_transform
#print axioms sheet_real
#print axioms sheet_support
#print axioms sheet_transform

end Tidal.Recoil

end ADM.Slice
