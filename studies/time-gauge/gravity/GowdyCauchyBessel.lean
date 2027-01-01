import GowdyBackTrig
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Square-integrable spatial fields and their normalized Fourier coordinates

One arbitrary phase per positive frequency forms an orthonormal sequence.
Only Bessel's inequality is required. Completeness is irrelevant here.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set MeasureTheory Real
set_option maxHeartbeats 850000

def spatialMeasure : Measure ℝ := volume.restrict (Ioc 0 (2*π))
def SpatialL2 (f : ℝ → ℝ) : Prop := MemLp f 2 spatialMeasure

theorem continuous_L2 {f : ℝ → ℝ} (h : Continuous f) : SpatialL2 f := by
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  exact ((h.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem spatial_inner {f g : ℝ → ℝ} (hf : MemLp f 2 spatialMeasure)
    (hg : MemLp g 2 spatialMeasure) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x in 0..2*π, f x * g x := by
  rw [L2.inner_def,intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2*π by positivity)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  simp only [hx,hy,RCLike.inner_apply',conj_trivial]

def test (θ : ℕ → ℝ) (n : ℕ) := Back.harmonic (n+1) (θ n) (√π)⁻¹

theorem test_mem (θ : ℕ → ℝ) (n : ℕ) : MemLp (test θ n) 2 spatialMeasure := by
  apply continuous_L2
  unfold test Back.harmonic
  fun_prop

def testLp (θ : ℕ → ℝ) (n : ℕ) := (test_mem θ n).toLp _

theorem test_orthonormal (θ : ℕ → ℝ) : Orthonormal ℝ (testLp θ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [testLp,testLp,spatial_inner]
  split_ifs with h
  · subst j
    simpa only [sub_self,Real.cos_zero] using
      Back.harmonic_same (Nat.succ_pos i) (θ i) (θ i)
  · exact Back.harmonic_orthogonal (Nat.succ_ne_succ.mpr h) _ _ _ _

def fourier (θ : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∫ x in 0..2*π, test θ n x * f x

theorem bessel {f : ℝ → ℝ} (h : SpatialL2 f) (θ : ℕ → ℝ) :
    Summable (fun n => fourier θ f n ^ 2) := by
  change MemLp f 2 spatialMeasure at h
  have b := (test_orthonormal θ).inner_products_summable (h.toLp f)
  simpa only [testLp,spatial_inner,Real.norm_eq_abs,sq_abs,fourier] using b

def coordinates (f : ℝ → ℝ) := (fourier (fun _ => 0) f, fourier (fun _ => -(π/2)) f)

theorem cos_coordinate (f : ℝ → ℝ) (n : ℕ) :
    (coordinates f).1 n = ∫ x in 0..2*π, (√π)⁻¹ * cos (((n:ℝ)+1)*x) * f x := by
  simp only [coordinates, fourier, test, Back.harmonic, Nat.cast_add, Nat.cast_one,add_zero]

theorem sin_coordinate (f : ℝ → ℝ) (n : ℕ) :
    (coordinates f).2 n = ∫ x in 0..2*π, (√π)⁻¹ * sin (((n:ℝ)+1)*x) * f x := by
  simp only [coordinates, fourier, test, Back.harmonic, Nat.cast_add, Nat.cast_one,
    ← sub_eq_add_neg,Real.cos_sub_pi_div_two]

theorem coordinates_summable {f : ℝ → ℝ} (h : SpatialL2 f) :
    Summable (fun n => (coordinates f).1 n ^ 2 + (coordinates f).2 n ^ 2) :=
  (bessel h _).add (bessel h _)

#print axioms continuous_L2
#print axioms spatial_inner
#print axioms test_mem
#print axioms test_orthonormal
#print axioms bessel
#print axioms cos_coordinate
#print axioms sin_coordinate
#print axioms coordinates_summable
end ADM.Gowdy.Cauchy
