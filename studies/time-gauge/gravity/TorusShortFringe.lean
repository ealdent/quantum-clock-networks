import TorusShortInterference

/-! # A uniformly calibrated interference fringe on the physical Hilbert space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (read read_initial probability probability_stable balanced balanced_unit)
variable {A : Family} {α β : Labels} {L K κ : ℝ} {p q : ℝ → ↥neutral}

def plus (p q : ℝ → ↥neutral) (h : ℝ) := balanced (p h) (q h) 1

def fringe (ν v : ℝ) := (1 + Real.cos (ν * v))/2

def scan (A : Family) (κ s : ℝ) (p x : ℝ → ↥neutral) (h v : ℝ) :=
  TorusRead.read (A h) (κ/h) s (p h) (x h) (s+h*v)

def Survival (A : Family) (κ s ν : ℝ) (x : ℝ → ↥neutral) :=
  ∀ D ≥ 0, ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 D,
    |scan A κ s x x h v - fringe ν v| ≤ ε

theorem interference (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K)
    (hp : Localized α p) (hq : Localized β q) (ho : ∀ h > 0, ⟪p h,q h⟫_ℂ = 0) (κ : ℝ) :
    Survival A κ s (κ*(K-L)) (plus p q) := by
  intro D hD ε he
  have hd : 0 < ε/4 := by positivity
  filter_upwards [self_mem_nhdsWithin,local_phase ha hl hp κ D hD _ hd,
    local_phase ha hk hq κ D hD _ hd] with h hh h1 h2 v hv
  have hu : ‖plus p q h‖ = 1 :=
    balanced_unit (hp.unit h hh) (hq.unit h hh) (ho h hh) norm_one
  have hu' : ‖propagator A κ s h v (plus p q h)‖ = 1 := by rw [propagator,Path.U_norm,hu]
  have hu'' : ‖phasor κ L v • balanced (p h) (q h) (phasor κ (K-L) v)‖ = 1 := by
    rw [norm_smul,phasor_norm,one_mul]
    exact balanced_unit (hp.unit h hh) (hq.unit h hh) (ho h hh) (phasor_norm _ _ _)
  have hm := (probability_stable hu hu' hu'').trans (mul_le_mul_of_nonneg_left
    (approximate_balanced _ (h1 v hv) (h2 v hv)) zero_le_two)
  unfold plus at hm
  rw [coherent_probability (hp.unit h hh) (hq.unit h hh) (ho h hh)
    (phasor_norm _ _ _) (phasor_norm _ _ _),phasor_re] at hm
  exact hm.trans_eq (by ring)

def halfPeriod (ν : ℝ) := Real.pi/|ν|

variable {ν : ℝ} {x : ℝ → ↥neutral}

theorem duration_pos (hw : ν ≠ 0) : 0 < halfPeriod ν :=
  div_pos Real.pi_pos (abs_pos.mpr hw)

theorem anti (hw : ν ≠ 0) : StrictAntiOn (fringe ν) (Icc 0 (halfPeriod ν)) := by
  have he (y : ℝ) (hy : y ∈ Icc 0 (halfPeriod ν)) : |ν| * y ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg (abs_nonneg _) hy.1,(mul_le_mul_of_nonneg_left hy.2
      (abs_nonneg _)).trans_eq (mul_div_cancel₀ _ (abs_ne_zero.mpr hw))⟩
  have hc (v : ℝ) : Real.cos (ν*v) = Real.cos (|ν| * v) := by
    rcases hw.lt_or_gt with hn|hn
    · rw [abs_of_neg hn,neg_mul,Real.cos_neg]
    · rw [abs_of_pos hn]
  intro y hy z hz hyz
  have hh := Real.strictAntiOn_cos (he y hy) (he z hz)
    (mul_lt_mul_of_pos_left hyz (abs_pos.mpr hw))
  rw [fringe,fringe,hc z,hc y]
  linarith

theorem binary (hs : Survival A κ s ν x) (hu : ∀ h > 0, ‖x h‖ = 1) (hw : ν ≠ 0) :
    (∀ h > 0, scan A κ s x x h 0 = 1) ∧
      Tendsto (fun h => scan A κ s x x h (halfPeriod ν)) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h hh
    rw [scan,mul_zero,add_zero,read_initial,probability,inner_self_eq_norm_sq_to_K,hu h hh]
    norm_num
  have he : fringe ν (halfPeriod ν) = 0 := by
    have hg : |ν| * halfPeriod ν = Real.pi := mul_div_cancel₀ _ (abs_ne_zero.mpr hw)
    rw [fringe]
    have hz : Real.cos (ν * halfPeriod ν) = -1 := by
      rcases hw.lt_or_gt with hn|hn
      · rw [abs_of_neg hn,neg_mul] at hg
        rw [← Real.cos_neg,hg,Real.cos_pi]
      · rw [abs_of_pos hn] at hg
        rw [hg,Real.cos_pi]
    rw [hz]; norm_num
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [hs _ (duration_pos hw).le _ (half_pos hε)] with h hh
  rw [Real.dist_eq,← he]
  exact (hh _ ⟨(duration_pos hw).le,le_rfl⟩).trans_lt (half_lt_self hε)

#print axioms interference
#print axioms duration_pos
#print axioms anti
#print axioms binary

end ADM.Quantum.TorusAtlas.Clip.Short
