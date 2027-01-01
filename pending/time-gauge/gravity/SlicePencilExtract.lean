import SlicePencilPhase

/-! # Extraction of a fixed observable from arbitrarily ill-conditioned local combinations -/
noncomputable section
namespace ADM.Slice
open Filter Pair GroupLaw
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A B C W Y Z : Op E}

namespace Pencil

variable {F M : ℝ → Op E}

/-- The coefficients may grow arbitrarily rapidly and need no regularity.
The hypotheses on the three probe operators are local to 0 and ±t. -/
theorem extract (hc : ContinuousAt F 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), IsSelfAdjoint (M t))
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Commute (M t) (M (-t)) ∧ Commute (M t) (M 0))
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), Commute (F t) (M t))
    (hY : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ a b c : ℝ, Y = a • M t + b • M (-t) + c • M 0) :
    Commute (F 0) Y := by
  apply Commute.symm
  apply commute_of_kicks
  intro r
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ)
  have hz : Tendsto (fun t => 2*‖F 0 - F t‖ + 2*‖F 0 - F (-t)‖)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have ha := ((tendsto_const_nhds (x := F 0)).sub hc.tendsto).norm.const_mul (2:ℝ)
    simpa only [Function.comp_def,sub_self,norm_zero,mul_zero,add_zero] using
      (ha.add (ha.comp hn)).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hu : ‖F 0 * kick r Y - kick r Y * F 0‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
    have hall := hs.and (hp.and hm)
    filter_upwards [hY,eventually_nhdsWithin_of_eventually_nhds hall,
      eventually_nhdsWithin_of_eventually_nhds (hn.eventually hall)] with t hy ht hn'
    obtain ⟨a,b,c,he⟩ := hy
    rw [he]
    exact three_bound ht.1 hn'.1 hs.self_of_nhds ht.2.1.1 ht.2.1.2 hn'.2.1.2
      ht.2.2 hn'.2.2 hm.self_of_nhds r a b c
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hu)).symm

def eval (W Y Z : Op E) (t : ℝ) : Op E := W + t • Y + t^2 • Z

omit [CompleteSpace E] in
@[simp] theorem eval_zero (W Y Z : Op E) : eval W Y Z 0 = W := by simp [eval]

theorem coefficients (hc : ContinuousAt F 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), IsSelfAdjoint (eval W Y Z t))
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Commute (eval W Y Z t) (eval W Y Z (-t)) ∧
      Commute (eval W Y Z t) W)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), Commute (F t) (eval W Y Z t)) :
    Commute (F 0) W ∧ Commute (F 0) Y ∧ Commute (F 0) Z := by
  have hp' : ∀ᶠ t in 𝓝 (0:ℝ), Commute (eval W Y Z t) (eval W Y Z (-t)) ∧
      Commute (eval W Y Z t) (eval W Y Z 0) := by simpa only [eval_zero] using hp
  refine ⟨by simpa only [eval_zero] using hm.self_of_nhds,extract hc hs hp' hm ?_,
    extract hc hs hp' hm ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    have h : t ≠ 0 := ht
    have he : eval W Y Z t - eval W Y Z (-t) = (2*t) • Y := by unfold eval; module
    refine ⟨(2*t)⁻¹, -((2*t)⁻¹), 0, ?_⟩
    rw [zero_smul,add_zero,neg_smul,← sub_eq_add_neg,← smul_sub,he,
      inv_smul_smul₀ (mul_ne_zero two_ne_zero h)]
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    have h : t ≠ 0 := ht
    have he : eval W Y Z t + eval W Y Z (-t) + (-2 : ℝ) • eval W Y Z 0 =
        (2*t^2) • Z := by unfold eval; module
    refine ⟨(2*t^2)⁻¹,(2*t^2)⁻¹,(2*t^2)⁻¹ * (-2), ?_⟩
    rw [mul_smul,← smul_add,← smul_add,he,inv_smul_smul₀ (mul_ne_zero two_ne_zero (pow_ne_zero _ h))]

/-- The frozen coupling commutes at every parameter, with no smallness restriction. -/
theorem all (hc : ContinuousAt F 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), IsSelfAdjoint (eval W Y Z t))
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Commute (eval W Y Z t) (eval W Y Z (-t)) ∧
      Commute (eval W Y Z t) W)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), Commute (F t) (eval W Y Z t)) (r : ℝ) :
    Commute (F 0) (eval W Y Z r) := by
  obtain ⟨hw,hy,hz⟩ := coefficients hc hs hp hm
  exact (hw.add_right (hy.smul_right r)).add_right (hz.smul_right (r^2))

end Pencil

#print axioms Pencil.extract
#print axioms Pencil.coefficients
#print axioms Pencil.all

end ADM.Slice
