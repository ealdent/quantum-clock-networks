import GowdyBeamMeasure

/-! # A single joint reading determines the elapsed orbit area in the semiclassical limit -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open Defect (J)
variable {a b ε A h : ℝ}

def bad (L ε : ℝ) := {x : ℝ × ℝ | misses L ε x.1 x.2}

theorem measurable_bad (L ε : ℝ) : MeasurableSet (bad L ε) := by
  exact (measurableSet_le measurable_snd measurable_const).union
    (measurableSet_le measurable_const
      (((measurable_fst.div measurable_snd).sub_const L).abs))

def experiment (ha : 0 < a) (hb : 0 < b) (hab : a < b) (A h : ℝ) :=
  jointLaw (strict zero_lt_one ha hb hab) (Set.Ioi 0) (initial A h)

theorem experiment_probability (ha : 0 < a) (hb : 0 < b) (hab : a < b) (A h : ℝ) :
    IsProbabilityMeasure (experiment ha hb hab A h) :=
  joint_probability _ _ _ (initial_unit A h)

theorem trial_bound (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A)
    (he : 0 < ε) (hh : 0 < h) (hw : 0 < mass A h) :
    (experiment ha hb hab A h).real (bad (b-a) ε) ≤
      (risk (bandLaw (strict zero_lt_one ha hb hab) (Set.Ioi 0) A h) h ((b-a)*J A) +
        risk (chargeLaw (strict zero_lt_one ha hb hab) 0 (initial A h)) h (J A) *
          (ε+(b-a))^2)*2 / (ε*J A)^2 := by
  have hq := (signed_moment (strict zero_lt_one ha hb hab) hh hw
    (by norm_num : (1:ℝ)^2 = 1) (i:=0) (by rw [low_freq,low_data]) Fock.origin).1
  rw [at_launch,one_mul] at hq
  have hp : 0 < J A := by unfold J; positivity
  rw [experiment,Measure.real,joint_born _ _ _ (measurable_bad _ _),
    ENNReal.toReal_ofReal (sq_nonneg _)]
  exact ratio_bound hh (sub_pos.mpr hab).le hp he
    (band_moment (strict zero_lt_one ha hb hab) (Set.Ioi 0) A hh _).1 hq

/-- The estimator is the ratio of the high-pass change to the fundamental charge.
    The event includes a nonpositive denominator. The detector still measures
    the actual operator for the given interval. -/
theorem elapsed (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A)
    (he : 0 < ε) :
    Tendsto (fun h => (experiment ha hb hab A h).real (bad (b-a) ε)) small (𝓝 0) := by
  have hf := shell_risk ha hb hab hA (fun _ => Set.Ioi 0) (Eventually.of_forall fun _ =>
    ⟨Nat.not_lt_zero _,Nat.succ_pos _⟩)
  have hg := low_signed (strict zero_lt_one ha hb hab) hA (fun _ => Fock.origin)
  simp only [at_launch] at hg
  have hp := ((hf.add (hg.mul_const ((ε+(b-a))^2))).mul_const 2).div_const ((ε*J A)^2)
  simp only [zero_mul,add_zero,zero_div] at hp
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hp
  filter_upwards [h_pos,mass_pos hA] with h hh hw
  exact trial_bound ha hb hab hA he hh hw

#print axioms experiment_probability
#print axioms trial_bound
#print axioms elapsed

end ADM.Gowdy.Beam
