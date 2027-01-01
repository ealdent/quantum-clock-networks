import TorusMotionFlowPropagation

/-! # Reading the scale-free metric from one bounded physical shear operator -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}


open TorusAtlas.Homogeneous (Clock signal initialSpeed reading_exact)
variable {j : Fin 5} {p r R ξ : ℝ}

namespace Readout

/-- The detector reads a single homogeneous position in units of the
chart radius. The outer saturation bounds it by one on all labels. -/
def detector (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) : Detector :=
  shearDetector zero_lt_one j (a⁻¹ • shearX ρ)

def meter (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) : AntiWick.Infinite.End :=
  ((detector a ρ j).dilate (sqrt h)).act

theorem continuous (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) :
    Continuous (detector a ρ j).value :=
  (shearDetector_lifts zero_lt_one j _).continuous (shearProbe_smooth _ _ _)

theorem hermitian (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) :
    IsSelfAdjoint (meter a ρ j h) :=
  physical_selfAdjoint _ _ _ ((detector a ρ j).dilate (sqrt h)).invariant

theorem contraction (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) :
    ‖meter a ρ j h‖ ≤ 1 :=
  physical_norm _ _ ((detector a ρ j).dilate (sqrt h)).bounded
    ((detector a ρ j).dilate (sqrt h)).invariant

/-- A classical calibration from the actual normalized metric tensor. -/
def pointer (u : Atlas s c) (a : ℝ) (γ : ℝ → TorusAtlas.State) (j : Fin 5) (t : ℝ) :=
  a⁻¹ * signal u γ j t

def speed (u : Atlas s c) (a : ℝ) (j : Fin 5) (p : ℝ) :=
  a⁻¹ * (initialSpeed u j p / 2)

theorem speed_pos (ha : 0 < a) (hc : Clock u j p ξ γ) : 0 < speed u a j p :=
  mul_pos (inv_pos.mpr ha) (half_pos hc.forward)

theorem exact_reading (q : Segment u a T ε γ) (ha : 0 < a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (j : Fin 5) (ht : |t| ≤ T) :
    (detector a ρ j).value (label β ρ γ t) = pointer u a γ j t := by
  change TorusAtlas.Clip.single 1 ((a⁻¹ • shearX ρ) (label β ρ γ t (.inl j))) = _
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,label,shearX_canonical,
    pointer,signal,reading_exact (q.solution.inside _ (q.in_time ht))]
  refine shear_clip_eq zero_lt_one ?_
  have h := hom_center ((norm_fst_le _).trans (q.small _ ht)) j
  rw [abs_mul,abs_of_pos (inv_pos.mpr ha),inv_mul_lt_iff₀ ha]
  exact h.trans_lt (by linarith)

/-- Vanishing residual for every localized input, uniformly on the
entire two-sided segment, for the actual continuum state. -/
theorem strong (q : Segment u a T ε γ) (w : Window u a) (b : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) (j : Fin 5) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖meter a ρ j h (packetState β ρ w ψ h t) -
        (pointer u a γ j t:ℂ) • packetState β ρ w ψ h t‖) := by
  obtain ⟨_,_,v⟩ := q.propagation w b β ρ
  intro δ hδ
  filter_upwards [(v ψ hp).2.2.2.1 _ (continuous a ρ j) δ hδ] with h hh t ht
  rw [← exact_reading q w.pos β ρ j ht]
  exact hh t ht

theorem pointer_cont (q : Segment u a T ε γ) (j : Fin 5) :
    ContinuousOn (pointer u a γ j) (Icc (-T) T) := by
  intro t ht
  exact (continuousAt_const.mul
    (q.solution.signal_deriv j (q.in_time (abs_le.mpr ht))).continuousAt).continuousWithinAt

theorem separated (ha : 0 < a) (hc : Clock u j p ξ γ) (hm : T < ξ)
    (hr : |r| ≤ T) (ht : |t| ≤ T) :
    speed u a j p * |r-t| ≤ |pointer u a γ j r - pointer u a γ j t| := by
  have half (x y : ℝ) (hx : |x| ≤ T) (hy : |y| ≤ T) (hle : x ≤ y) :
      speed u a j p * |y-x| ≤ |pointer u a γ j y - pointer u a γ j x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle),speed,mul_assoc,pointer,pointer,← mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (hc.bounds (abs_lt.mp (hx.trans_lt hm)) (abs_lt.mp (hy.trans_lt hm)) hle).1
      (inv_pos.mpr ha).le).trans (le_abs_self _)
  rcases le_total t r with h|h
  · exact half t r ht hr h
  rw [abs_sub_comm,abs_sub_comm (pointer _ _ _ _ _)]
  exact half r t hr ht h

/-- A deterministic closest reading. The fallback is unused on a valid
segment, and no measurability of a continuum of choices is needed since
the quantum measurement has a finite output alphabet. -/
def decode (T : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ v : ℝ, |v| ≤ T ∧ ∀ t, |t| ≤ T → |f v - y| ≤ |f t - y|
    then h.choose else 0

theorem decode_spec (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-T) T)) (y : ℝ) :
    |decode T f y| ≤ T ∧ ∀ t, |t| ≤ T → |f (decode T f y) - y| ≤ |f t - y| := by
  have h : ∃ v : ℝ, |v| ≤ T ∧ ∀ t, |t| ≤ T → |f v - y| ≤ |f t - y| := by
    obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (neg_le_self hT)) (hf.sub (continuousOn_const (c:=y)) |>.abs)
    exact ⟨v,abs_le.mpr hv,fun _ ht => hmin (abs_le.mp ht)⟩
  rw [decode,dif_pos h]
  exact h.choose_spec

theorem decode_bound (q : Segment u a T ε γ) (ha : 0 < a) (hc : Clock u j p ξ γ)
    (hm : T < ξ) (ht : |t| ≤ T) (y : ℝ) :
    speed u a j p / 2 * |decode T (pointer u a γ j) y - t| ≤ |y - pointer u a γ j t| := by
  let f := pointer u a γ j
  let r := decode T f y
  have h := decode_spec q.time (pointer_cont q j) y
  have h₁ := separated ha hc hm h.1 ht
  have h₂ : |f r - y| ≤ |y - f t| := (h.2 t ht).trans_eq (abs_sub_comm _ _)
  have h₃ := abs_sub_le (f r) y (f t)
  change speed u a j p * |r-t| ≤ |f r-f t| at h₁
  change speed u a j p/2 * |r-t| ≤ |y-f t|
  linarith only [h₁,h₂,h₃]

#print axioms strong
#print axioms decode_bound
end Readout

end ADM.Quantum.Motion
