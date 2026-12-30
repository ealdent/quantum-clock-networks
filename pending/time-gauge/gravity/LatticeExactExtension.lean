import LatticeExactAmplitude
import LatticeLiftExtension
import LatticeExactLinear

/-! # A smooth canonical curve from a jointly convergent correction

A local inverse to the sinusoidal amplitude restores the initial parameter.
The extra factor of t² preserves the given canonical tangent exactly.
-/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open LatticeLift
open LatticeCharge (Site Data SmoothSlice synth)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

def lifted (δ : ℝ) (k : Tensor R) (Z : ℝ → Tensor R) (t : ℝ) :=
  t • k + t^2 • Z (Real.arcsin (t/δ))

theorem lifted_symm {δ : ℝ} {k : Tensor R} {Z : ℝ → Tensor R}
    (hk : Sym k) (hs : ∀ s, Sym (Z s)) (t : ℝ) : Sym (lifted δ k Z t) :=
  sym_plus (sym_scale hk t) (sym_scale (hs _) _)

private theorem arc_domain {t δ : ℝ} (hd : 0 < δ) (ht : |t| < δ) : |t/δ| < 1 := by
  rw [abs_div,abs_of_pos hd,div_lt_one hd]
  exact ht

theorem amp_right {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝 (0:ℝ), amp δ (Real.arcsin (t/δ)) = t := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  obtain ⟨a,b⟩ := abs_lt.mp (arc_domain hd ht)
  rw [amp,Real.sin_arcsin a.le b.le,mul_div_cancel₀ _ hd.ne']

private theorem arc_smooth {x : ℝ} (hx : |x| < 1) : ContDiffAt ℝ ∞ Real.arcsin x := by
  obtain ⟨a,b⟩ := abs_lt.mp hx
  have hp : 0 < Real.cos (Real.arcsin x) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith [a,b])
  exact Real.sinPartialHomeomorph.contDiffAt_symm_deriv hp.ne' ⟨a,b⟩
    (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt

private theorem reindex {δ r : ℝ} (hd : 0 < δ) {F : ℝ → R} (hf : Cost F r) :
    SmoothNear (fun t => F (Real.arcsin (t/δ))) := by
  refine ⟨δ,hd,?_⟩
  intro y hy
  have v : ContDiffAt ℝ ∞ (fun z : ℝ × Point => (Real.arcsin (z.1/δ),z.2)) y :=
    ((arc_smooth (arc_domain hd (show |y.1| < δ from hy))).comp y
      (contDiffAt_fst.div_const δ)).prodMk contDiffAt_snd
  exact (hf.smooth.contDiffAt.comp y v).contDiffWithinAt

private theorem correction_smooth {δ r : ℝ} (hd : 0 < δ) {F : ℝ → R} (hf : Cost F r) :
    SmoothSlice (fun t => t^2 • F (Real.arcsin (t/δ))) 0 := by
  refine ⟨?_,?_⟩
  · have h := SmoothNear.param.mul (SmoothNear.param.mul (reindex hd hf))
    simpa only [smul_mul_assoc,one_mul,smul_smul,pow_two] using h
  intro x
  have v : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.arcsin (t/δ), x)) 0 :=
    ((arc_smooth (show |(0:ℝ)/δ| < 1 by simp)).comp 0
      (contDiffAt_id.div_const δ)).prodMk contDiffAt_const
  have d := ((hf.smooth.contDiffAt.comp (0:ℝ) v).differentiableAt (by simp)).hasDerivAt
  have e := ((hasDerivAt_id' (0:ℝ)).pow 2).mul d
  simpa [Function.comp_def,smul_eq_mul] using e

private theorem packed_correction {δ r : ℝ} (hd : 0 < δ) {Z : ℝ → Tensor R}
    (hr : ∀ i j, Cost (fun s => Z s i j) r) (i : J) :
    SmoothSlice (fun t => packT (t^2 • Z (Real.arcsin (t/δ))) i) 0 := by
  rcases i with _ | ⟨i,j⟩
  · apply LatticeCharge.smooth_affine 0 0
    filter_upwards with t
    change (0:R) = 0 + t • (0:R)
    simp
  · exact correction_smooth hd (hr i j)

theorem lift_smooth (S : Finset Site) (x p : Data) (c : ℝ) {δ : ℝ} (hd : 0 < δ)
    {Z : ℝ → Tensor R} {r : ℝ} (hr : ∀ i j, Cost (fun s => Z s i j) r) :
    LatticeCharge.Extension 0 c S x p (path (metricField S x)) (fun t =>
      HJ.movedMomentum c (path (metricField S x) t) (packT (lifted δ (metricField S p) Z t))) := by
  constructor
  · rw [path_start,HJ.rescale_zero]; rfl
  · simp only [lifted,zero_smul,show (0:ℝ)^2 = 0 by norm_num,zero_add,map_zero]
  · intro i
    rw [Real.exp_zero,one_smul]
    exact smooth_config S x i
  · intro i
    simp only [neg_zero,Real.exp_zero,one_smul]
    have hm := LatticeCharge.volume_momentum_variation
      (z := path (metricField S x)) (LatticeCharge.projected_synth S x)
      (fun j => (smooth_config S x j).jets) i
    have hP : MatrixTaylor (metricField S x) (fun t : ℝ => t • metricField S p) := by
      intro a b
      simpa only [pow_one,Pi.smul_apply] using
        (Taylor.fixed (h := metricField S x) ((metric_tt S p).trig a b)).param_mul 1
    have h1 := (moved_regular (metric_tt S x) c hP i).smooth (metric_tt S x)
    have hz := packed_correction hd hr i
    have ht : Variation (fun t : ℝ => t • synth S p i) (synth S p i) := by
      simpa only [zero_add] using Variation.line 0 (synth S p i)
    constructor
    · simpa only [lifted,HJ.movedMomentum,map_add,Pi.add_apply,add_assoc] using h1.add hz.1
    · have hder := (((hm.smul c).add ht).add hz.jets.base).pointwise
      simpa only [lifted,HJ.movedMomentum,HJ.movedTangent,map_add,Pi.add_apply,map_smul,
        metric_pack,Pi.smul_apply,add_assoc,add_zero] using hder

#print axioms amp_right
#print axioms lifted_symm
#print axioms lift_smooth
end ADM.Quantum.LatticeExact
