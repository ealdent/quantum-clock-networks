import HalfStationaryBase

/-!
# A single geometric limit for the stationary scalar channel

At fixed smooth h take q = exp(4t/3) δ and φ = exp(−t) h. All
fields along this curve are admissible. Each scalar integral is
already exact, each energy integral tends to zero by the first
derivative at the stationary zero, and every low label decays.
-/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight Filter
open Half (generator Low)
open HalfFock (P)
open scoped Topology
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

def curve (h : R) (t : ℝ) : Q := HJ.rescale (4/3*t) (flat (Real.exp (-t) • h))

theorem curve_metric (h : R) (t : ℝ) : (g (curve h t)).q = Real.exp (4/3*t) • delta := rfl

theorem curve_scalar (h : R) (t : ℝ) : phi (curve h t) = Real.exp (-t) • h := rfl

private theorem flat_line (h : R) (a : L) :
    HasDerivAt (fun r : ℝ => region.calculus.value (flat (r • h)) a)
      (avg (region.velocity (flat 0) a (pack (0,h)))) 0 := by
  rw [region.euler]
  have hd := region.calculus.dval (flat 0) (pack (0,h)) a
  apply hd.congr_of_eventuallyEq
  filter_upwards [move_line (flat 0) (0,h) (fun i j => rfl)] with r hr
  have he : flat (r • h) = region.calculus.vary (flat 0) (pack (0,h)) r := by
    apply Subtype.ext
    change (flat (r • h)).val = (region.move (flat 0) (pack (0,h)) r).val
    rw [hr]
    funext j
    rcases j with _ | ⟨i,j⟩
    · change r • h = 0 + r • h
      rw [zero_add]
    · change (delta : Tensor R) i j = delta i j + r • (0:R)
      rw [smul_zero,add_zero]
  rw [he]

private theorem small : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
    Eventually.of_forall (fun _ => Real.exp_pos _)⟩

theorem low_limit {a : L} (ha : Low a) (h : R) :
    Tendsto (fun t => region.calculus.value (curve h t) a) atTop (𝓝 0) := by
  obtain ⟨d,hd,e⟩ := ha
  have hs (t : ℝ) : region.calculus.value (curve h t) a =
      Real.exp (d*(4/3)*t) * region.calculus.value (flat (Real.exp (-t) • h)) a := by
    rw [mul_assoc]
    exact finite_weight _ _ e
  simp only [hs]
  have ht := (flat_line h a).continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin small)
  have hd' : Tendsto (fun t : ℝ => Real.exp (d*(4/3)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show d*(4/3) < 0 by linarith))
  simpa only [Function.comp_def,zero_mul] using hd'.mul ht

private theorem top_value (v : Interaction) (f h : R) (t : ℝ) :
    region.calculus.value (curve h t) (generator v f) =
      Real.exp t * region.calculus.value (flat (Real.exp (-t) • h)) (generator v f) := by
  have k := finite_weight (4/3*t) (flat (Real.exp (-t) • h)) (Half.generator_weight v f)
  rw [ofLabel_eval,ofLabel_eval,show 3/4*(4/3*t) = t by ring] at k
  exact k

private theorem flat_half (h : R) : region.read (flat h) halfDensity = 1 := by
  apply eval_ext
  intro x
  rw [read_halfDensity,map_one]
  change Real.sqrt (Real.sqrt (eval x (det (delta : Tensor R)))) = 1
  simp [det,delta]

theorem clock_value (f h : R) (t : ℝ) :
    region.calculus.value (curve h t) (generator identity f) = avg (f*h) := by
  rw [top_value]
  change Real.exp t * avg (region.read _ _) = _
  rw [generator,smearedHalf,map_mul (region.read _),map_mul (region.read _),
    Region.read_const,flat_half,mul_one]
  change Real.exp t * avg (f * (Real.exp (-t) • h)) = _
  rw [mul_smul_comm,map_smul,smul_eq_mul,Real.exp_neg,mul_inv_cancel_left₀ (Real.exp_pos _).ne']

theorem energy_limit (u : Interaction) (r : Critical u) (f h : R) :
    Tendsto (fun t => region.calculus.value (curve h t) (generator u f)) atTop (𝓝 0) := by
  have hz : region.calculus.value (flat 0) (generator u f) = 0 := by
    change avg (region.read _ _) = 0
    rw [generator,map_mul (region.read _),r.value,mul_zero,map_zero]
  have hv : region.velocity (flat 0) (generator u f) (pack (0,h)) = 0 := by
    rw [generator,Region.velocity_mul,r.value,u.field,r.slope,zero_mul,mul_zero,mul_zero,add_zero]
  have hd := flat_line h (generator u f)
  rw [hv,map_zero] at hd
  have hi := hd.tendsto_slope_zero_right.comp small
  simp only [top_value]
  simpa only [Function.comp_def,zero_add,zero_smul,hz,sub_zero,smul_eq_mul,Real.exp_neg,inv_inv]
    using hi

#print axioms curve_metric
#print axioms curve_scalar
#print axioms clock_value
#print axioms energy_limit
#print axioms low_limit
end ADM.Quantum.Stationary
