import GowdyBeamJoint

/-! # Minimality in the quantum joint law -/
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
variable {A a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)

theorem at_launch (A h : ℝ) : ψ A h Fock.origin = initial A h := evolve_self _ _

/-- Amount by which the higher harmonics exceed the compulsory cost of
    neutralizing the fundamental. Its reference is the exact spectral floor. -/
def slack (ha : 0 < a) (hb : 0 < b) (z : Balanced) :=
  value (accumulated zero_lt_one ha hb) (Set.Ioi 0) z -
    value (accumulated zero_lt_one ha hb) (Set.Ioi 0) empty - (b-a)*|signed 0 z|

include hab in
theorem slack_nonneg (z : Balanced) : 0 ≤ slack ha hb z :=
  sub_nonneg.mpr (tail_minimum ha hb hab z)

def slackLaw (ha : 0 < a) (hb : 0 < b) (hab : a < b) (A h : ℝ) :=
  Coordinates.law (strict zero_lt_one ha hb hab).eigenbasis (slack ha hb) (initial A h)

theorem slack_probability (A h : ℝ) : IsProbabilityMeasure (slackLaw ha hb hab A h) :=
  Coordinates.probability _ _ (initial_unit A h)

theorem slack_bound (hA : 0 < A) :
    ∀ᶠ h in small, Integrable (fun r => (h*r-0)^2) (slackLaw ha hb hab A h) ∧
    risk (slackLaw ha hb hab A h) h 0 ≤
      (risk (bandLaw (strict zero_lt_one ha hb hab) (Set.Ioi 0) A h) h ((b-a)*J A) +
        (h*value (accumulated zero_lt_one ha hb) (Set.Ioi 0) empty)^2 +
        risk (chargeLaw (strict zero_lt_one ha hb hab) 0 (initial A h)) h (J A) * (b-a)^2)*3 := by
  filter_upwards [h_pos,mass_pos hA] with h hh hw
  have he := (signed_moment (strict zero_lt_one ha hb hab) hh hw
    (by norm_num : (1:ℝ)^2 = 1)
    (i:=0) (by rw [low_freq,low_data]) Fock.origin).1
  rw [at_launch,one_mul] at he
  exact residual_risk (initial_unit A h) (sub_pos.mpr hab).le hh.le
    (fun z => ⟨slack_nonneg ha hb hab z,le_rfl⟩)
    (band_moment (strict zero_lt_one ha hb hab) (Set.Ioi 0) A hh _).1 he

theorem sharp (hA : 0 < A) :
    Tendsto (fun h => risk (slackLaw ha hb hab A h) h 0) small (𝓝 0) := by
  have hf := shell_risk ha hb hab hA (fun _ => Set.Ioi 0) (Eventually.of_forall fun _ =>
    ⟨Nat.not_lt_zero _,Nat.succ_pos _⟩)
  have hg := low_signed (strict zero_lt_one ha hb hab) hA (fun _ => Fock.origin)
  simp only [at_launch] at hg
  have hh : Tendsto (fun h : ℝ => h) small (𝓝 0) := nhdsWithin_le_nhds
  have hp := (hh.mul_const (value (accumulated zero_lt_one ha hb) (Set.Ioi 0) empty)).pow 2
  have he := ((hf.add hp).add (hg.mul_const ((b-a)^2))).mul_const 3
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((slack_bound ha hb hab hA).mono fun _ h => h.2) he

theorem sharp_probability (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun h => (slackLaw ha hb hab A h).real {z | ε ≤ |h*z|}) small (𝓝 0) := by
  simpa only [sub_zero] using outliers hε
    ((slack_bound ha hb hab hA).mono fun _ h => h.1) (sharp ha hb hab hA)

#print axioms slack_nonneg
#print axioms sharp
#print axioms sharp_probability

end ADM.Gowdy.Beam
