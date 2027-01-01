import HJObservation
import HJSupport
import HJSampleFinite

/-! # Quantum recovery of log-volume time from the position tower

One positive sine frequency per integer and one fixed unit tensor
polarization suffice under the stated product assumption. The time
conversion uses the known signed branch and a unit reference size.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open MeasureTheory Filter Riccati
open scoped Topology
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 240000

def sampleTime (c : ℝ) (y : ℕ → ℝ) :=
  -Real.log (Sample.estimate y) / (2*hubble c)

theorem measurable_time (c : ℝ) : Measurable (sampleTime c) :=
  Sample.measurable_estimate.log.neg.div_const _

variable {c : ℝ} (hc : c ≠ 0) (t : ℝ) {B : ℕ → ℂ} (hd : admissibleData c B)
    {p : ℂ} (hp : p^2 = -1) (hp' : 0 < c*p.im) (hB : Tendsto B atTop (𝓝 p))

include hc in
theorem decode_time (y : ℕ → ℝ) (h : Sample.estimate y = 1 / size c t ^ 2) :
    sampleTime c y = t := by
  rw [sampleTime, h, one_div, Real.log_inv, neg_neg, size, ← Real.exp_nat_mul,
    Real.log_exp, hubble]
  push_cast
  field_simp

include hc hd hp hp' hB

theorem exact_reading :
    ∀ᵐ y ∂observations c t B, sampleTime c y = t :=
  (recover_scale t hc hd hp hp' hB).mono (decode_time hc t)

theorem time_law :
    (observations c t B).map (sampleTime c) = Measure.dirac t := by
  rw [Measure.map_congr (show sampleTime c =ᵐ[observations c t B] (fun _ => t) from
    exact_reading hc t hd hp hp' hB), Measure.map_const, measure_univ, one_smul]

theorem rough :
    ∀ᵐ y ∂observations c t B, ¬ Summable (fun n => y n ^ 2) := by
  refine (Sample.recover (power_limit t hc hd hp hp' hB)).mono fun y hy hs => ?_
  have hn : 0 < 1 / size c t ^ 2 := by have := size_pos c t; positivity
  exact hn.ne (tendsto_nhds_unique (Sample.square_limit hs) hy)

theorem outside :
    ∀ᵐ y ∂observations c t B, ∀ b d : ℝ, b^2 + d^2 = 1 →
      ∀ w : Wheeler.Fields J, y ≠ Sample.coefficients b d w := by
  refine (rough hc t hd hp hp' hB).mono fun y hy b d h w e => ?_
  apply hy
  rw [e]
  exact Sample.smooth_coefficients b d h w

theorem singular_times {s : ℝ} (hst : s ≠ t) :
    observations c s B ⟂ₘ observations c t B := by
  apply Sample.singular (power_limit s hc hd hp hp' hB) (power_limit t hc hd hp hp' hB)
  intro e
  have ex : ∃ y : ℕ → ℝ, Sample.estimate y = 1 / size c s ^ 2 :=
    (recover_scale s hc hd hp hp' hB).exists
  obtain ⟨y,hy⟩ := ex
  exact hst ((decode_time hc s y hy).symm.trans (decode_time hc t y (hy.trans e)))

omit hp hp' hB in
theorem finite_impossible {s : ℝ} (hst : s ≠ t) (F : Finset ℕ)
    (f : (↥F → ℝ) → ℝ) (hs : ∀ᵐ y ∂Sample.marginal (sigma c s B) F, f y = s) :
    ¬ ∀ᵐ y ∂Sample.marginal (sigma c t B) F, f y = t := by
  intro ht
  exact hst (Sample.finite_exact F (fun i _ => iff_of_false (sigma_pos s hc hd i).ne'
    (sigma_pos t hc hd i).ne') f hs ht)

#print axioms measurable_time
#print axioms exact_reading
#print axioms time_law
#print axioms rough
#print axioms outside
#print axioms singular_times
#print axioms finite_impossible
end ADM.Quantum.HJ.Flow
