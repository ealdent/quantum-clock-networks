import OscillatorWeyl
import HalfVariancePhase
import GowdyProductKernel

/-! # Continuum Gaussian Weyl states above the vacuum threshold

The same three Hilbert factors realize every finite matrix of
twisted overlaps. The extra two are commuting classical translations.
No countability, finite mode truncation or ultraviolet limit enters.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open ADM.Gowdy.Product

def Positive (κ s : ℝ) : Prop :=
  ∀ {ι : Type} (f g : ι → R), Gram.Positive fun i j => twisted κ s (f i) (g i) (f j) (g j)

theorem chi_origin (κ s : ℝ) : chi κ s 0 0 = 1 := by simp [chi,B_zero]

theorem chi_line (κ s : ℝ) (f g : R) :
    Continuous (fun t : ℝ => chi κ s (t • f) (t • g)) := by
  simp only [chi,B_smul_left,B_smul]
  fun_prop

theorem chi_coordinate (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) (f : R) :
    chi κ s f 0 = Variance.phase (Real.sqrt s) f 1 := by
  rw [Variance.phase_vacuum,Real.sq_sqrt hs,Complex.ofReal_exp,chi,B_zero,mul_zero,
    add_zero,B,pow_two]
  push_cast
  congr 1
  ring

theorem old_series (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) (f : R) :
    HasSum (fun n => coefficient (-Complex.I) n * Variance.moment (Real.sqrt s) (field f ^ n))
      (chi κ s f 0) := by
  rw [chi_coordinate κ hs]
  simpa only [mul_one] using Variance.phase_series (Real.sqrt s) f 1

def noise (s : ℝ) (f : R) := U (Real.sqrt s • f) (embed 1)

theorem noise_gram {s : ℝ} (hs : 0 ≤ s) (f u : R) :
    ⟪noise s f,noise s u⟫_ℂ = Complex.exp (-(s:ℂ)*B (u-f) (u-f)/2) := by
  rw [noise,noise,Variance.overlap s hs,Complex.ofReal_exp,pow_two,B]
  push_cast
  congr 1
  ring

theorem three_factors {m s : ℝ} (hm : 0 < m) (hs : floorVariance m ≤ s)
    (f g u v : R) :
    twisted (m^2) s f g u v =
      ⟪W m f g (embed 1),W m u v (embed 1)⟫_ℂ *
      ⟪noise (s-floorVariance m) f,noise (s-floorVariance m) u⟫_ℂ *
      ⟪noise (m^2*(s-floorVariance m)) g,noise (m^2*(s-floorVariance m)) v⟫_ℂ := by
  have he := sub_nonneg.mpr hs
  rw [W_gram hm,noise_gram he,noise_gram (mul_nonneg (sq_nonneg m) he)]
  simp only [twisted,chi,←Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_mul]
  congr 1
  ring

theorem positive {m s : ℝ} (hm : 0 < m) (hs : floorVariance m ≤ s) :
    Positive (m^2) s := by
  intro ι f g
  have e := ((Gram.one.mul (fun i => W m (f i) (g i) (embed 1))).mul
    (fun i => noise (s-floorVariance m) (f i))).mul
    (fun i => noise (m^2*(s-floorVariance m)) (g i))
  simpa only [one_mul,←three_factors hm hs] using e

#print axioms chi_coordinate
#print axioms old_series
#print axioms three_factors
#print axioms positive
end ADM.Quantum.HalfFock.Oscillator
