import OscillatorADMActual

/-! # Compact-direction closure versus full unit-ball closure for the Einstein branch -/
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

open HalfFock.Oscillator.Profile (state)
open HalfFock.Oscillator.Approx.Smoothing (CompactSet trial allowed compact_graph compact_image)
variable {S T : Set R}

variable {κ a b d Λ : ℝ} {u : Interaction}

theorem speed_ne (phase : a*c = -4) : rateH c ≠ 0 := by
  have e : c ≠ 0 := by intro g; rw [g,mul_zero] at phase; norm_num at phase
  unfold rateH
  exact div_ne_zero (mul_ne_zero (by norm_num) e) (by norm_num)

/-- A fixed clock value and one test wave per tolerance, tested against
all the unit lapses. The threshold for the asymptotic scale is still
permitted to depend on the lapse and the continuation. -/
def DressedUniform (hm : 0 < m) (c a : ℝ) (u : Interaction) (Λ : ℝ)
    (hs : Positive σ) (v : Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : tests m, ∀ r, (∀ x, |eval x r| ≤ 1) → ∀ J,
    Extends hm hs J → ‖J w.val - v‖ < ε ∧
      ∀ᶠ t in atTop, ‖J (dressed t c a m u Λ r w.val)‖ < ε

theorem dressed_uniform_transfer (model : Model u κ b d) (branch : Branch Λ c)
    (phase : a*c = -4) (mass : κ = m^2 + rateH c^2) (hm : 0 < m)
    (hs : Positive σ) (v : Space) :
    DressedUniform hm c a u Λ hs v ↔ UniformHere hm c hs v := by
  constructor
  · intro h ε he
    obtain ⟨w,e⟩ := h (ε/2) (by positivity)
    obtain ⟨J,hJ⟩ := extensions hm hs
    have p := (e 0 (by simp) J hJ).1
    rw [hJ.input_eq hm _] at p
    refine ⟨w,p.trans (half_lt_self he),fun r hr => ?_⟩
    have b := (dressed_action model branch phase mass hm hs hJ w r).norm
    exact (le_of_tendsto b ((e r hr J hJ).2.mono fun _ z => z.le)).trans_lt (half_lt_self he)
  intro h ε he
  obtain ⟨w,x,y⟩ := h ε he
  refine ⟨w,fun r hr J hJ => ?_⟩
  rw [hJ.input_eq hm _]
  exact ⟨x,(dressed_action model branch phase mass hm hs hJ w r).norm.eventually
    (gt_mem_nhds (y r hr))⟩

theorem dressed_uniform_vacuum (model : Model u κ b d) (branch : Branch Λ c)
    (phase : a*c = -4) (mass : κ = m^2 + rateH c^2) (hm : 0 < m)
    (hs : Positive σ) (v : Space) :
    DressedUniform hm c a u Λ hs v ↔ ∃ z : ℂ, v = z • embed 1 :=
  (dressed_uniform_transfer model branch phase mass hm hs v).trans (uniform_vacuum hm c hs v)

/-- With the derived speed, both finite spans and arbitrary sup-norm
compact patches recover exactly the weak local solution space. -/
theorem einstein_graph (model : Model u κ b d) (branch : Branch Λ c)
    (phase : a*c = -4) (mass : κ = m^2 + rateH c^2) (hm : 0 < m) (Ψ : R → Space) :
    (DressedClosure hm c a u Λ Ψ ↔ Solution m (rateH c) Ψ) ∧
    (CompactClosure hm c Ψ ↔ Solution m (rateH c) Ψ) ∧
    (Closure hm c Ψ ↔ Solution m (rateH c) Ψ) :=
  ⟨dressed_solution model branch phase mass hm (speed_ne phase),
    compact_solution hm (speed_ne phase),closure_solution hm (speed_ne phase)⟩

theorem einstein_packet (model : Model u κ b d) (branch : Branch Λ c)
    (phase : a*c = -4) (mass : κ = m^2 + rateH c^2) (hm : 0 < m)
    {σ₀ : R} (h₀ : Positive σ₀) (hs : Positive σ) :
    DressedClosure hm c a u Λ (HalfFock.Oscillator.Profile.packet m (rateH c) σ₀) ∧
    ¬DressedUniform hm c a u Λ hs (HalfFock.Oscillator.Profile.packet m (rateH c) σ₀ σ) := by
  rw [dressed_solution model branch phase mass hm (speed_ne phase),
    dressed_uniform_transfer model branch phase mass hm hs]
  exact ⟨HalfFock.Oscillator.Profile.packet_solution m (speed_ne phase) σ₀,
    (packet_distinction hm (speed_ne phase) h₀ hs).2⟩

#print axioms speed_ne
#print axioms dressed_uniform_vacuum
#print axioms einstein_graph
#print axioms einstein_packet
end WaveGraph
end ADM.Quantum.Response
