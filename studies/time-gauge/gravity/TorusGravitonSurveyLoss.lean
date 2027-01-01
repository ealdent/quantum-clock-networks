import TorusGravitonSurveyApparatus

/-! # A single error criterion and increasing compact calibration sets -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}
open TorusAtlas.Clip.Boundary (particles)
open Sample (ev)
open Edge (travel travel_unit)
variable {K P : Set Parameters} {B : Set Hilbert} {δ : ℝ} {p : Parameters}
open Edge (elapsed duration)

/-- Signed proper duration in units of the reference length. -/
def span (p : Parameters) : ℝ := p.1 * elapsed p

def penalty (z : Parameters × Parameters) : ℝ :=
  max |elapsed z.1 - elapsed z.2| (max |span z.1 - span z.2| (|elapsed z.2| * dist z.1 z.2))

theorem penalty_continuous : Continuous penalty := by
  unfold penalty span elapsed
  fun_prop

theorem penalty_zero {p q : Parameters} (he : code q = code p) : penalty (q,p) = 0 := by
  rcases code_iff.mp he with rfl | ⟨h₁,h₂⟩
  · simp [penalty]
  · simp [penalty,span,elapsed,h₁,h₂]

theorem penalty_duration (s : ℝ) (p q : Parameters) :
    |duration s q - duration s p| ≤ exp s * penalty (q,p) := by
  rw [duration,duration,mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos s)]
  exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (Real.exp_pos _).le

theorem penalty_dist {p q : Parameters} (ht : η ≤ |elapsed p|) :
    η * dist q p ≤ penalty (q,p) :=
  (mul_le_mul_of_nonneg_right ht dist_nonneg).trans
    (le_max_of_le_right (le_max_right _ _))

/-- Every finite pair of endpoints with nonzero scale is eventually included. -/
def box (b : ℕ) : Set Parameters :=
  Metric.closedBall 0 ((b:ℝ)+1) ∩ {p | 1 ≤ ((b:ℝ)+1) * |p.1|}

theorem box_compact (b : ℕ) : IsCompact (box b) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))

theorem box_nonempty (b : ℕ) : (box b).Nonempty := by
  refine ⟨(1,0,0),?_,?_⟩
  · simp [Metric.mem_closedBall,Prod.norm_def]
  · change 1 ≤ ((b:ℝ)+1)*|(1:ℝ)|
    simp

theorem box_valid (b : ℕ) (p : Parameters) (hp : p ∈ box b) : p.1 ≠ 0 := by
  intro he
  have h : 1 ≤ ((b:ℝ)+1)*|p.1| := hp.2
  norm_num [he] at h

theorem covers {k a : ℝ} (hk : k ≠ 0) :
    ∀ᶠ b : ℕ in atTop, ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → (k,x,t) ∈ box b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |k|),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/|k|))]
    with b ha hb hd x t hx ht
  have hl : (b:ℝ) ≤ (b:ℝ)+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨?_,(div_le_iff₀ (abs_pos.mpr hk)).mp (hd.trans hl)⟩
  simpa only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] using
    (max_le (hb.trans hl) ((max_le hx ht).trans (ha.trans hl)))

#print axioms penalty_continuous
#print axioms penalty_zero
#print axioms penalty_duration
#print axioms penalty_dist
#print axioms box_compact
#print axioms box_nonempty
#print axioms box_valid
#print axioms covers

end ADM.Quantum.Osgood.Pair.Survey
