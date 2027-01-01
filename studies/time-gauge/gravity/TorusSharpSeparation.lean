import TorusSharpHusimiGap

/-! # Accurate clocks can coexist with arbitrarily poor shear moments -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode law)
open AntiWick.Infinite.Packet (husimi)
open AntiWick.Infinite.Packet.Cost (Within)
open Husimi (miss)
variable {X Y : State}

def JointReading (T : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (γ : ℝ → Input) (X : State) : Prop :=
  ∀ δ > 0, UniformZero (𝓝[>] 0) T (fun h t =>
    husimi (X h t) h (miss (label β ρ γ t) δ))

theorem JointReading.close (hx : JointReading T β ρ γ X)
    (hu : ∀ h > 0, ∀ t, ‖X h t‖ = 1) (hv : ∀ h > 0, ∀ t, ‖Y h t‖ = 1)
    (hd : ∀ h > 0, ∀ t, ‖Y h t - X h t‖ ≤ h) : JointReading T β ρ γ Y := by
  intro δ hδ r hr
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hx δ hδ _ (half_pos hr),
    h0.eventually (gt_mem_nhds (by positivity : 0 < r/4))] with h hh he hm
  intro t ht
  let B := miss (label β ρ γ t) δ
  have hb := miss_gap (label β ρ γ t) δ h (hv h hh t) (hu h hh t)
  have ha := abs_sub_abs_le_abs_sub (husimi (Y h t) h B) (husimi (X h t) h B)
  linarith only [ha,hb,he t ht,hd h hh t,show h < r/4 from hm]

/-- Accurate readings in probability and arbitrarily bad second moments for the
same joint experiment, throughout the same interacting motion. -/
theorem probability_without_moments (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hi : Initialized (label β ρ γ 0) ψ) (b : ℝ → ℕ) (R : ℝ → ℝ) :
    ∃ z : ℝ → D, let φ := fun h => j (z h)
      let Y := packetState β ρ w φ
      Localized (label β ρ γ 0) φ ∧ (∀ C, Within ψ C → Within φ C) ∧
      BandAll w.pos ρ T γ b Y ∧ JointReading T β ρ γ Y ∧ Unresolved T ρ R Y ∧
      ∀ h > 0, ∀ t, |t| ≤ T → 0 ≤ R h → ∀ i,
        (ρ.val^2/2+1/(2*ρ.val^2))*(R h)^2 + h/2 <
          ∫ z, husimiError i h (label β ρ γ t (mode i)) (Y h t) z ∂law AllMode := by
  obtain ⟨z,hz,hk,he,hb,hr⟩ := no_finite_budget q hc hi b R
  obtain ⟨_,_,hp⟩ := hc β ρ
  have hx : JointReading T β ρ γ (packetState β ρ w ψ) :=
    fun _ hd => moving_husimi_tail q hc hi hd
  have hy := (hp _ hz).1
  refine ⟨z,hz,hk,hb,hx.close (hp ψ hi.localized).1 hy (fun h hh => (he h hh).2),hr,?_⟩
  intro h hh t ht hR i
  rw [husimi_label]
  exact (hr.error hy hh ht hR i _ _).2
#print axioms JointReading.close
#print axioms probability_without_moments

end ADM.Quantum.Sharp.Free
