import SliceDistinctData
import SliceDistinctMarked

/-! # Distinct homogeneous vacuum histories at the same log scale -/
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

theorem initial_derivative (q : Launch u a j p T ε γ) :
    HasDerivAt (signal u γ j) (initialSpeed u j p) 0 := by
  have hd := q.clock.signal_deriv j q.clock.start
  rw [q.clock.initial] at hd
  exact hd

theorem scale_agreement (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (ht : |t| ≤ min T₁ T₂) :
    (γ₁ t).1 = s+t ∧ (γ₂ t).1 = s+t ∧
      scaleSquared (u.q (γ₁ t)) = Real.exp (2*(s+t)) ∧
      scaleSquared (u.q (γ₂ t)) = Real.exp (2*(s+t)) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  exact ⟨q₁.segment.scale h₁,q₂.segment.scale h₂,
    by rw [scale_exact (q₁.clock.inside _ (q₁.inside h₁)),q₁.segment.scale h₁],
    by rw [scale_exact (q₂.clock.inside _ (q₂.inside h₂)),q₂.segment.scale h₂]⟩

/-- For each fixed overall metric multiplier the two histories can be matched
at at most one pair of times. The two pullbacks may use different maps. -/
theorem marked_unique (h : Separated q₁ q₂) {r₁ r₂ t₁ t₂ d : ℝ}
    (hr₁ : |r₁| ≤ T₁) (hr₂ : |r₂| ≤ T₂) (ht₁ : |t₁| ≤ T₁) (ht₂ : |t₂| ≤ T₂)
    (h₁ : Marked d (u.q (γ₁ r₁)) (u.q (γ₂ r₂)))
    (h₂ : Marked d (u.q (γ₁ t₁)) (u.q (γ₂ t₂))) :
    r₁ = t₁ ∧ r₂ = t₂ := by
  obtain ⟨hs,hf⟩ := marked_data q₁ q₂ hr₁ hr₂ h₁
  obtain ⟨ht,hg⟩ := marked_data q₁ q₂ ht₁ ht₂ h₂
  have he : t₁-r₁ = t₂-r₂ := by linarith only [Real.exp_injective (hf.symm.trans hg)]
  have hp := div_pos q₁.clock.forward (by norm_num : (0:ℝ) < 4)
  suffices hx : r₁ = t₁ from ⟨hx,by linarith only [he,hx]⟩
  rcases lt_trichotomy r₁ t₁ with hlt|heq|hgt
  · have hb := signal_increment h hr₁ hr₂ ht₁ ht₂ hlt.le he
    rw [hs,ht,sub_self,sub_self,sub_zero] at hb
    exact False.elim ((mul_pos hp (sub_pos.mpr hlt)).not_ge hb)
  · exact heq
  have hb := signal_increment h ht₁ ht₂ hr₁ hr₂ hgt.le (by linarith only [he])
  rw [hs,ht,sub_self,sub_self,sub_zero] at hb
  exact False.elim ((mul_pos hp (sub_pos.mpr hgt)).not_ge hb)

#print axioms initial_derivative
#print axioms scale_agreement
#print axioms marked_unique
end ADM.Slice.Distinct
