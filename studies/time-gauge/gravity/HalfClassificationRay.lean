import HalfClassification
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Approaching the reduced profiles with actual scalar and metric data

At a zero of the effective potential, a shrinking scalar variation and
an expanding metric test every first-order profile that the scalar can
produce. Every low label tends to zero on the very same configurations.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification.Ray
open TorusSpace Wheeler HJ Weight Filter
open scoped Topology
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1400000

variable {v : Interaction}

/-- Perturb the scalar and then rescale the metric. -/
def curve (z : Q) (w : Fields J) (t : ℝ) :=
  HJ.rescale t (region.calculus.vary z w (Real.exp (-(3/4)*t)))

def profileChange (v : Interaction) (z : Q) (w : Fields J) :=
  region.read z halfDensity * (region.read z v.slope * region.velocity z scalar w)

private theorem shrinking : Tendsto (fun t : ℝ => Real.exp (-(3/4)*t)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall (fun t => Real.exp_pos _)⟩
  exact Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -(3/4:ℝ) < 0 by norm_num))

private theorem low {a : L} (ha : Low a) (z : Q) (w : Fields J) :
    Tendsto (fun t => region.calculus.value (curve z w t) a) atTop (𝓝 0) := by
  obtain ⟨d,hd,e⟩ := ha
  have h (t : ℝ) : region.calculus.value (curve z w t) a = Real.exp (d*t) *
      region.calculus.value (region.calculus.vary z w (Real.exp (-(3/4)*t))) a :=
    finite_weight t _ e
  simp only [h]
  have ht := (region.calculus.dval z w a).continuousAt.tendsto.comp
    (tendsto_nhds_of_tendsto_nhdsWithin shrinking)
  have hd' : Tendsto (fun t : ℝ => Real.exp (d*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hd)
  simpa only [Function.comp_def,zero_mul] using hd'.mul ht

private theorem top (z : Q) (hz : region.read z v.val = 0) (w : Fields J) (f : R) :
    Tendsto (fun t => region.calculus.value (curve z w t) (generator v f))
      atTop (𝓝 (avg (f * profileChange v z w))) := by
  have h0 : region.calculus.value z (generator v f) = 0 := by
    change avg (region.read z (generator v f)) = 0
    rw [generator,map_mul,hz,mul_zero,map_zero]
  have hd := region.calculus.dval z w (generator v f)
  have e : region.calculus.pair (region.calculus.momentum z (generator v f)) w =
      avg (f * profileChange v z w) := by
    change pairing (region.mom z _) w = _
    rw [← region.euler,generator,Region.velocity_mul,hz,mul_zero,zero_add,
      smearedHalf,map_mul (region.read z),Region.read_const,v.field,profileChange,mul_assoc]
  rw [e] at hd
  have hh := hd.tendsto_slope_zero_right.comp shrinking
  have hs (t : ℝ) : region.calculus.value (curve z w t) (generator v f) =
      Real.exp (3/4*t) * region.calculus.value (region.calculus.vary z w
        (Real.exp (-(3/4)*t))) (generator v f) := finite_weight t _ (generator_weight v f)
  simp only [hs]
  simpa only [Function.comp_def,zero_add,region.calculus.start,h0,sub_zero,
    smul_eq_mul,neg_mul,Real.exp_neg,inv_inv] using hh

theorem label_limit (r : Reference v) (z : Q) (hz : region.read z v.val = 0)
    (w : Fields J) {a : L} (ha : Allowed v a) :
    Tendsto (fun t => region.calculus.value (curve z w t) a) atTop
      (𝓝 (coordinate r (profileChange v z w) a)) := by
  rcases ha with hl | ⟨f,hf⟩
  · rw [coordinate_low r _ hl]
    exact low hl z w
  rw [coordinate_image r _ hf]
  have he (q : Q) : region.calculus.value q a = region.calculus.value q (generator v f) := by
    rw [← ofLabel_eval,hf,ofLabel_eval]
  simp only [he]
  exact top z hz w f

theorem test_limit (r : Reference v) (z : Q) (hz : region.read z v.val = 0)
    (w : Fields J) (p : Space v) :
    Tendsto (fun t => p.val.val (curve z w t)) atTop
      (𝓝 ((reduce r p).val (profileChange v z w))) := by
  simp only [reduce_val]
  refine Weight.induction (fun p => Tendsto (fun t => p.val.val (curve z w t)) atTop
    (𝓝 (evalAt (coordinate_ok r (profileChange v z w)) p))) ?_ ?_ ?_ ?_ p
  · dsimp only
    rw [show evalAt (coordinate_ok r (profileChange v z w)) (start _) = 1 from
      evalAt_seed _]
    simp only [start,seed_apply]
    exact tendsto_const_nhds
  · intro p q hp hq
    rw [map_add]
    exact hp.add hq
  · intro c p hp
    rw [map_smul]
    exact tendsto_const_nhds.smul hp
  · intro a ha p hp
    rw [eval_insert]
    simp only [insert_val,mult_apply]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (label_limit r z hz w ha)).mul hp

theorem nonneg_limit {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F atTop (𝓝 c))
    (hn : ∀ t, OrderTest.Nonneg (F t)) : OrderTest.Nonneg c := by
  have hr (t : ℝ) : 0 ≤ (F t).re := by
    obtain ⟨x,hx,he⟩ := hn t
    rwa [he,Complex.ofReal_re]
  have hi (t : ℝ) : (F t).im = 0 := by
    obtain ⟨x,_,he⟩ := hn t
    rw [he,Complex.ofReal_im]
  refine ⟨c.re,ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp h) hr,
    Complex.ext rfl ?_⟩
  have hm := Complex.continuous_im.continuousAt.tendsto.comp h
  simp only [Function.comp_def,hi] at hm
  exact tendsto_nhds_unique hm tendsto_const_nhds

theorem test_nonnegative (r : Reference v) (z : Q) (hz : region.read z v.val = 0)
    (w : Fields J) {p : Space v} (hp : OrderTest.Pointwise p) :
    OrderTest.Nonneg ((reduce r p).val (profileChange v z w)) :=
  nonneg_limit (test_limit r z hz w p) (fun _ => hp _)

private theorem scalar_speed (z : Q) (w : Fields J) : region.velocity z scalar w = w none := by
  rw [velocity_scalar]
  change (2:ℝ)⁻¹ • (w none + w none) = _
  rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem profile_zero (v : Interaction) (z : Q) : profileChange v z 0 = 0 := by
  rw [profileChange,scalar_speed,Pi.zero_apply,mul_zero,mul_zero]

theorem profile_onto (z : Q) (hs : ∀ x : Point, eval x (region.read z v.slope) ≠ 0) :
    Function.Surjective (profileChange v z) := by
  let r := reciprocal (region.read z v.slope) hs
  have h : region.read z v.slope * r = 1 := mul_reciprocal _ hs
  have hf : region.read z halfDensity * region.read z factor = 1 := by
    rw [mul_comm,← map_mul,factor_half,map_one]
  intro g
  refine ⟨fun _ => r * (region.read z factor * g),?_⟩
  rw [profileChange,scalar_speed,← mul_assoc (region.read z v.slope),h,one_mul,← mul_assoc,hf,one_mul]

#print axioms label_limit
#print axioms test_limit
#print axioms test_nonnegative
#print axioms profile_onto
end ADM.Quantum.Half.Classification.Ray
