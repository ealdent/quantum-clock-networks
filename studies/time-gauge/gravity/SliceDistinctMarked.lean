import SliceDistinctRates

/-! # Rigidity of marked pullbacks across two launches -/
noncomputable section
namespace ADM.Slice.Distinct
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous
open Quantum.Motion (Launch launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {s c a δ p T ε p₁ T₁ ε₁ p₂ T₂ ε₂ r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

variable {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

open TorusSpace
open Quantum.LatticeLift (pair_rate)

variable {X Y : Vec R} {d : ℝ}

/-- Spatial reparametrization by a periodic displacement with a smooth
periodic right inverse, allowing a positive metric multiplier. -/
def Marked (d : ℝ) (g₁ g₂ : Tensor R) : Prop :=
  0 < d ∧ ∃ X Y : Vec R, Function.RightInverse (relabel Y) (relabel X) ∧ Pulls X d g₁ g₂

/-- The shear readings agree and the multiplier is fixed by the log scales. -/
theorem marked_data (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (hr : |r| ≤ T₁) (ht : |t| ≤ T₂) (h : Marked d (u.q (γ₁ r)) (u.q (γ₂ t))) :
    signal u γ₁ j r = signal u γ₂ j t ∧ d = Real.exp (2*(t-r)) := by
  obtain ⟨hd,X,Y,hi,hf⟩ := h
  have br := q₁.clock.inside r (q₁.inside hr)
  have bt := q₂.clock.inside t (q₂.inside ht)
  have he := (pull_rigid ((q₁.segment.pure hr).metric_shift br)
    ((q₂.segment.pure ht).metric_shift bt)
    (positive_definite (u.z (γ₁ r))) (positive_definite (u.z (γ₂ t)))
    hd hf (hf.inverse hd.ne' hi)).2
  constructor
  · rw [signal,signal,he,reading_scale _ _ hd.ne']
  have he' : scaleSquared (u.q (γ₂ t)) = d * scaleSquared (u.q (γ₁ r)) := by
    rw [he,scaleSquared,scaleSquared,pair_rate,map_smul,smul_eq_mul,mul_div_assoc]
  rw [scale_exact bt,scale_exact br,q₁.segment.scale hr,q₂.segment.scale ht] at he'
  apply mul_right_cancel₀ (Real.exp_pos (2*(s+r))).ne'
  rw [← he',← Real.exp_add]
  congr 1
  ring

/-- If the overall scale is fixed, even allowing different launch times
of observation, the only matching pair consists of the two initial slices. -/
theorem marked_unit (h : Separated q₁ q₂) (hr : |r| ≤ T₁) (ht : |t| ≤ T₂)
    (hm : Marked 1 (u.q (γ₁ r)) (u.q (γ₂ t))) : r = 0 ∧ t = 0 := by
  obtain ⟨hs,hd⟩ := marked_data q₁ q₂ hr ht hm
  have he := Real.exp_injective (hd.symm.trans Real.exp_zero.symm)
  have he' : t = r := by linarith only [he]
  rcases candidate_times h hr ht hs with hz|hlt
  · exact hz
  rw [he'] at hlt
  linarith only [hlt,abs_nonneg r]

/-- This exclusion works at both signs of time and for different observation times. -/
theorem no_marked (h : Separated q₁ q₂) (hr : |r| ≤ T₁) (ht : |t| ≤ T₂)
    (hn : r ≠ 0) (hm : |t| ≤ 2 * |r|) (d : ℝ) :
    ¬Marked d (u.q (γ₁ r)) (u.q (γ₂ t)) := by
  intro he
  rcases candidate_times h hr ht (marked_data q₁ q₂ hr ht he).1 with hz|hlt
  · exact hn hz.1
  exact hlt.not_ge hm

theorem no_relabel (h : Separated q₁ q₂) (ht : 0 < t) (hm : t ≤ min T₁ T₂)
    (hi : Function.RightInverse (relabel Y) (relabel X)) (hd : 0 < d) :
    ¬Pulls X d (u.q (γ₁ t)) (u.q (γ₂ t)) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (show |t| ≤ min T₁ T₂ by rwa [abs_of_pos ht])
  exact fun hf => no_marked h h₁ h₂ ht.ne' (by linarith only [abs_nonneg t]) d
    ⟨hd,X,Y,hi,hf⟩

#print axioms marked_data
#print axioms marked_unit
#print axioms no_marked
#print axioms no_relabel
end ADM.Slice.Distinct
