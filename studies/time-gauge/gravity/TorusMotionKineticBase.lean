import TorusMotionAbsorbLimit
import TorusMotionJoint
import TorusMotionDivergence

/-! # Kinetic contribution on a moving homogeneous background -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusStaticKin (reduce hess)
open TorusLapse (Cap)
open Real (sqrt)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c C K δ η m y : ℝ} {u : Atlas s c} {d e : Input}

/-- The weighted kinetic term of the wave energy. The inverse volume
here is the constant background value. -/
def kineticTerm (u : Atlas s c) (d : Input) :=
  eval 0 (g (u.core (low d))).w *
    avg (kin (g (u.core (low d))).q (waveP u d) (waveP u d))

namespace Kinetic

def weight (u : Atlas s c) (d : Input) := eval 0 (g (u.core (low d))).w

def bare (u : Atlas s c) (d : Input) :=
  avg (kin (g (u.core (low d))).q (waveP u d) (waveP u d))

theorem term (u : Atlas s c) (d : Input) :
    kineticTerm u d = weight u d * bare u d := rfl

theorem grad_size (d : Input) : G (waveQ d) ≤ waveSize d := by
  unfold waveSize H2 H1
  linarith only [M_nonneg (waveQ d),J_nonneg (waveQ d),M_nonneg (freeP d)]

theorem size_pos (d : Input) : 0 ≤ waveSize d := (G_nonneg _).trans (grad_size d)

/-- All bounds needed at the base of a secant. -/
structure Base (u : Atlas s c) (d : Input) (K : ℝ) : Prop where
  ball : Ball s u.t d
  cap : ∀ x, Cap x ((g (u.core (low d))).q - delta) (1/256000)
  reduced : Absorbed u d K
  strong : M (waveP u d) ≤ K * waveSize d
  div : W (divT chart (waveP u d)) ≤ waveSize d

theorem base_near (ha : ∀ᶠ d in 𝓝 (center s), Absorbed u d K)
    (hb : ∀ᶠ d in 𝓝 (center s), M (waveP u d) ≤ K * waveSize d) :
    ∀ᶠ d in 𝓝 (center s), Base u d K := by
  have hq := (low_tendsto s).eventually (q_small u (by norm_num : (0:ℝ) < 1/256000))
  filter_upwards [u.near,hq,ha,hb,divergence_small u one_pos] with d h hq ha hb hd
  rw [one_mul] at hd
  exact ⟨h,hq,ha,hb,hd.trans (grad_size d)⟩

theorem Base.weight_bound (h : Base u d K) : |weight u d| ≤ 2 := by
  have hv := TorusStaticCurv.volume_bound (h.cap 0) (by norm_num)
  rw [map_sub,map_one] at hv
  have hp := g_positive (u.core (low d)) 0
  rw [weight,Osgood.Static.inv_density,← one_div,abs_of_pos (by positivity),div_le_iff₀ hp]
  linarith only [(abs_le.mp hv).1]

/-- A tolerance η costs η on both scales. The Hessian estimate uses
the strong momentum size, the gradient estimate only the excess. -/
theorem Base.choose (h : Base u d K) (hk : 1 ≤ K) (hc : 36*K ≤ C) (hη : 0 < η) :
    ∃ f : R, M (hess f) ≤ C * (waveSize d + η) ∧
      M (reduce (g (u.core (low d))).b (waveP u d) f) ≤ C * (sqrt (excess u d) + η) ∧
      W (grad chart f) ≤ C * (sqrt (excess u d) + η) := by
  obtain ⟨f,_,he,hb⟩ := h.reduced.choose η hη
  have hq := gauge_entry (m:=1/256000) (by norm_num) h.cap
  have hscale := mul_le_mul_of_nonneg_right (show K ≤ C by linarith only [hk,hc])
    (add_nonneg (Real.sqrt_nonneg (excess u d)) hη.le)
  refine ⟨f,?_,(le_add_of_nonneg_right (W_nonneg _)).trans (hb.trans hscale),
    (le_add_of_nonneg_left (M_nonneg _)).trans (hb.trans hscale)⟩
  refine (gauge_hessian_bound h.cap he).trans ?_
  linarith only [gauge_pair_cap hq (waveP u d),h.strong,
    mul_le_mul_of_nonneg_right hc (size_pos d),
    mul_le_mul_of_nonneg_right (show 2 ≤ C by linarith only [hk,hc]) hη.le]

#print axioms base_near
#print axioms Base.choose
end Kinetic
end ADM.Quantum.Motion
