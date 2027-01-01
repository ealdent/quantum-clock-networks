import OscillatorADMGraph

/-! # Uniform-in-lapse bounds force the vacuum on the ADM core -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace WaveGraph
variable {m c : ℝ} {σ : R} {F : R → P} {Ψ : R → Space}

variable {v : Space}

def UniformHere (hm : 0 < m) (c : ℝ) (hs : Positive σ) (v : Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : tests m, ‖value hm hs w - v‖ < ε ∧
    ∀ r, (∀ x, |eval x r| ≤ 1) → ‖action hm c hs r w‖ < ε

theorem uniform_transfer (hm : 0 < m) (c : ℝ) (hs : Positive σ) (v : Space) :
    UniformHere hm c hs v ↔ AbsoluteAt m (rateH c) σ v := by
  constructor
  · intro a ε he
    obtain ⟨w,d,b⟩ := a ε he
    simp only [value_eq hm hs (joint w),action_eq hm c hs _ (joint w)] at d b
    exact ⟨sectionOf w,(joint w).section_mem,d,b⟩
  intro a ε he
  obtain ⟨F,h,d,b⟩ := a ε he
  refine ⟨lift m h,?_,?_⟩
  · rw [value_lift]; exact d
  · simp only [action_lift]; exact b

theorem uniform_vacuum (hm : 0 < m) (c : ℝ) (hs : Positive σ) (v : Space) :
    UniformHere hm c hs v ↔ ∃ z : ℂ, v = z • embed 1 :=
  (uniform_transfer hm c hs v).trans (absolute_iff hm.ne' hs)

theorem uniform_history (hm : 0 < m) (hs : Positive σ) (u : Solution m (rateH c) Ψ) :
    UniformHere hm c hs (Ψ σ) ↔ ∃ z : ℂ, ∀ τ, Positive τ → Ψ τ = z • embed 1 := by
  rw [uniform_transfer hm c hs, fixed_reference u hm.ne' hs,u.joint_iff hm.ne' hs]

/-- A quantitative identity using only slices of actual ADM waves on
the left. The right side is the number expectation in any presentation. -/
theorem high_frequency (hm : 0 < m) (c : ℝ) (hs : Positive σ) {w : tests m}
    (h : Cylinder m w.val F) :
    Tendsto (fun n => ‖action hm c hs (σ * HJ.mode n) w‖ ^ 2) atTop
      (𝓝 (m^2 * ((1/2:ℝ) * (HalfFock.form (F σ) (HalfFock.Oscillator.number 1 (F σ))).re))) := by
  simp only [action_eq hm c hs _ h]
  exact residual_energy h.section_mem m (rateH c) hs

theorem excitation_bound (hm : 0 < m) (c : ℝ) (hs : Positive σ) (w : tests m)
    {ε : ℝ} (h : ∀ n, ‖action hm c hs (σ * HJ.mode n) w‖ ≤ ε) :
    m^2 * ‖excess (value hm hs w)‖ ^ 2 ≤ 2 * ε^2 := by
  rw [value_eq hm hs (joint w)]
  simp only [action_eq hm c hs _ (joint w)] at h
  exact excess_bound (joint w).section_mem m (rateH c) hs h

theorem packet_distinction (hm : 0 < m) (hc : rateH c ≠ 0)
    {σ₀ : R} (h₀ : Positive σ₀) (hs : Positive σ) :
    Closure hm c (HalfFock.Oscillator.Profile.packet m (rateH c) σ₀) ∧
      ¬UniformHere hm c hs (HalfFock.Oscillator.Profile.packet m (rateH c) σ₀ σ) := by
  rw [transfer,uniform_transfer]
  exact packet_separation hm.ne' hc h₀ hs

#print axioms uniform_transfer
#print axioms uniform_vacuum
#print axioms uniform_history
#print axioms high_frequency
#print axioms excitation_bound
#print axioms packet_distinction
end WaveGraph
end ADM.Quantum.Response
