import SliceWeylProbePositive
import Mathlib.MeasureTheory.Integral.Pi

/-! # Compact normalized probes on the spatial three-torus -/

noncomputable section
namespace ADM.Slice.Tidal.Smear
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open AddCircle
variable {δ ε : ℝ}
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open LocalAction.Torus (chord chord_gt_iff)

abbrev Torus := Fin 3 → CircleT
abbrev haar : Measure Torus := Measure.pi (fun _ : Fin 3 => μ)

namespace Profile
variable (p : Profile δ) (q : Profile ε)

def probe3 (x : Torus) := ∏ i, p.probe (x i)

theorem probe3_continuous : Continuous p.probe3 := by
  unfold probe3
  exact continuous_finset_prod _ fun i _ => p.probe_continuous.comp (continuous_apply i)

theorem probe3_even (x : Torus) : p.probe3 (-x) = p.probe3 x := by
  simp only [probe3,Pi.neg_apply,p.probe_even]

theorem probe3_support {x y : X} (h : δ < chord x y) :
    p.probe3 (fun i => ((x i-y i:ℝ):CircleT)) = 0 := by
  obtain ⟨i,hi⟩ := chord_gt_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (p.probe_support hi)

theorem probe3_mean : (∫ x, p.probe3 x ∂haar) = 1 := by
  unfold probe3 haar
  rw [integral_fintype_prod_eq_pow,p.probe_mean,one_pow]

theorem probe3_fourier (k : Momentum) :
    (∫ x, (p.probe3 x : ℂ) * (∏ i, fourier (-(k i)) (x i)) ∂haar) =
      ((∏ i, p.a (k i) : ℝ):ℂ) := by
  simp only [probe3,Complex.ofReal_prod,probe_eq,← Finset.prod_mul_distrib,haar]
  rw [integral_fintype_prod_eq_prod (fun i : Fin 3 => fun z : CircleT =>
    p.spatial z * fourier (-(k i)) z)]
  simp only [p.recover]

theorem combine_probe3 (x : Torus) :
    (p.combine q).probe3 x = ∫ z, p.probe3 z * q.probe3 (x-z) ∂haar := by
  simp only [probe3,Pi.sub_apply,← Finset.prod_mul_distrib,haar]
  rw [integral_fintype_prod_eq_prod (fun i : Fin 3 => fun z : CircleT =>
    p.probe z * q.probe (x i-z))]
  simp only [combine_probe]

theorem probe_le (x : CircleT) : |p.probe x| ≤ ∑' n, p.a n := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,probe_eq]
  refine (norm_tsum_le_tsum_norm (p.spatial_sum x).summable.norm).trans_eq ?_
  refine tsum_congr fun n => ?_
  rw [norm_mul,show ‖fourier n x‖ = 1 from Circle.norm_coe _,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nonneg n)]

end Profile

theorem profile_bound (hd : 0 < δ) (hu : δ ≤ 1) (x : CircleT) :
    (profile hd hu).probe x ≤ 2*π/δ := by
  have hδ : 0 < δ/2 := by positivity
  have hs := weight_sum hδ (by linarith)
  refine (le_abs_self _).trans (((profile hd hu).probe_le x).trans
    (le_trans (((profile hd hu).summable).tsum_le_tsum ?_ hs.summable) ?_))
  · intro n
    change weight (δ/2) n * window (δ/4) n ^ 4 ≤ _
    refine mul_le_of_le_one_right (weight_pos _ _) ?_
    exact (le_abs_self _).trans (by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (window_le _ _))
  · rw [hs.tsum_eq]
    exact le_of_eq (by ring)

theorem profile3_bounds (hd : 0 < δ) (hu : δ ≤ 1) (x : Torus) :
    0 ≤ (profile hd hu).probe3 x ∧ (profile hd hu).probe3 x ≤ (2*π/δ)^3 := by
  constructor
  · exact Finset.prod_nonneg fun i _ => profile_nonnegative hd hu (x i)
  · refine (Finset.prod_le_prod (fun i _ => profile_nonnegative hd hu (x i))
      (fun i _ => profile_bound hd hu (x i))).trans_eq ?_
    simp [div_pow]

#print axioms Profile.probe3_mean
#print axioms Profile.probe3_fourier
#print axioms Profile.combine_probe3
#print axioms profile3_bounds
end ADM.Slice.Tidal.Smear
