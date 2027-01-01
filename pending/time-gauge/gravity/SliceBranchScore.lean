import SliceBranchDecode
import SliceBranchSeparate
import SliceBranchMeterOrthogonal

/-! # Scoring both clock readings against the Einstein solutions -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
/-- Success events used to score a reported triple. Only the scoring rule
uses the true branch, reading and tolerance. The detector and report do not. -/
def accurate (i : Bool) (t η : ℝ) (n : ℕ) : Finset (Fin (n+1)) := by
  classical
  exact Finset.univ.filter fun k =>
    let r := Sample.raw n k
    first r = i ∧ |scale q₁ q₂ r - t| < η ∧
    ∀ b : Gauge u, |properTime q₁ q₂ r - Proper.τ b (if i then γ₁ else γ₂) t| < η

theorem accurate_iff {i : Bool} {n : ℕ} {k : Fin (n+1)} :
    k ∈ accurate q₁ q₂ i t η n ↔
      first (Sample.raw n k) = i ∧ |scale q₁ q₂ (Sample.raw n k) - t| < η ∧
      ∀ b : Gauge u, |properTime q₁ q₂ (Sample.raw n k) -
        Proper.τ b (if i then γ₁ else γ₂) t| < η := by
  classical
  simp only [accurate,Finset.mem_filter,Finset.mem_univ,true_and]

theorem distinct_bins (t₁ t₂ η : ℝ) (n : ℕ) :
    Disjoint (accurate q₁ q₂ true t₁ η n) (accurate q₁ q₂ false t₂ η n) := by
  apply Finset.disjoint_left.mpr
  intro k h₁ h₂
  exact Bool.noConfusion (((accurate_iff q₁ q₂).mp h₁).1.symm.trans
    ((accurate_iff q₁ q₂).mp h₂).1)

/-- One threshold in h works on the full square of launch readings. -/
def Joint (D : ℝ) (ρ : TorusQuantum.Width) (n : ℝ → ℕ)
    (x y : ℝ → ℝ → ↥neutral) : Prop :=
  ∀ η > 0, ∀ δ > 0, ∀ᶠ h in 𝓝[>] 0,
    ∀ r t : ℝ, |r| ≤ D → |t| ≤ D → ∀ z w : ℂ, ‖z‖^2 + ‖w‖^2 = 1 →
    Resolved (meter a ρ j p₁ p₂ h) (n h) (x h r) (y h t)
      (normalized (z • x h r + w • y h t)) z w
      (accurate q₁ q₂ true r η (n h)) (accurate q₁ q₂ false t η (n h)) δ

theorem joint_of_signal (w : Window u a) (hD : D ≤ min T₁ T₂) (ρ : TorusQuantum.Width)
    {n : ℝ → ℕ} (hn : Tendsto n (𝓝[>] 0) atTop)
    {x y : ℝ → ℝ → ↥neutral}
    (hx : ∀ h > 0, ∀ t : ℝ, |t| ≤ D → ‖x h t‖ = 1)
    (hy : ∀ h > 0, ∀ t : ℝ, |t| ≤ D → ‖y h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) D (fun h t => ‖meter a ρ j p₁ p₂ h (x h t) -
      ((1/2 + Readout.pointer u a γ₁ j t/2 : ℝ) : ℂ) • x h t‖))
    (hs : UniformZero (𝓝[>] 0) D (fun h t => ‖meter a ρ j p₁ p₂ h (y h t) -
      ((-1/2 + Readout.pointer u a γ₂ j t/2 : ℝ) : ℂ) • y h t‖)) :
    Joint q₁ q₂ D ρ n x y := by
  intro η hη δ hδ
  obtain ⟨α,hα,h₁,h₂⟩ := calibrate q₁ q₂ w hη
  have hc := separate (K:=meter a ρ j p₁ p₂) (f:=fun t => 1/2 + Readout.pointer u a γ₁ j t/2)
    (g:=fun t => -1/2 + Readout.pointer u a γ₂ j t/2)
    (fun h _ => hermitian _ _ _ _ _ h) (fun h _ => contraction _ _ _ _ _ h)
    hn hx hy hr hs hα hδ
  filter_upwards [hc] with h hh r t hr' ht'
  refine hh r t hr' ht' _ _ (distinct_bins q₁ q₂ r t η (n h)) ?_ ?_
  · exact fun k hk => (accurate_iff q₁ q₂).mpr (h₁ r _ (hr'.trans (le_min_iff.mp hD).1) hk)
  · exact fun k hk => (accurate_iff q₁ q₂).mpr (h₂ t _ (ht'.trans (le_min_iff.mp hD).2) hk)
#print axioms accurate_iff
#print axioms distinct_bins
#print axioms joint_of_signal

end Branch

end ADM.Slice
