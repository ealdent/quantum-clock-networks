import SliceBranchHistoryMoments

/-! # Nonfactorization without a claim of phase sensitivity -/

noncomputable section
namespace ADM.Slice.Branch.History
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (Detector UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

/-- Ordered two-time correlation after subtracting the product of means. -/
def connected (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ξ : ℝ → ↥neutral) (A B : Query) (h : ℝ) : ℂ :=
  moment β ρ w ξ [A,B] h - moment β ρ w ξ [A] h * moment β ρ w ξ [B] h

/-- What remains if the same classical latent branch is used at the two times. -/
theorem covariance {z v : ℂ} (hz : ‖z‖^2 + ‖v‖^2 = 1) (r l r' l' : ℝ) :
    mix z v (r*r') (l*l') - mix z v r l * mix z v r' l' =
      ‖z‖^2 * ‖v‖^2 * (r-l) * (r'-l') := by
  rw [mix,mix,mix,show ‖v‖^2 = 1 - ‖z‖^2 by linarith only [hz]]
  ring

variable (hs : Split q₁ q₂ D) (hd : 0 ≤ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ) (hm : D ≤ min T₁ T₂)
include hs hd w hb hψ hχ
include hm
variable {z v : ℂ} (hz : ‖z‖^2 + ‖v‖^2 = 1)
include hz

theorem two_point (A B : Query) (hA : Continuous A.1.value) (hB : Continuous B.1.value)
    (ha : |A.2| ≤ D) (hb' : |B.2| ≤ D) :
    Tendsto (moment β ρ w (prepare ψ χ z v) [A,B]) (𝓝[>] 0)
      (𝓝 (mix z v (value β ρ γ₁ A * value β ρ γ₁ B)
        (value β ρ γ₂ A * value β ρ γ₂ B):ℂ)) := by
  have hL : ∀ q ∈ [A,B], Continuous q.1.value ∧ |q.2| ≤ D := by
    intro q hq
    rw [List.mem_cons,List.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact ⟨hA,ha⟩
    · exact ⟨hB,hb'⟩
  simpa only [classical,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    moment_limit hs hd w hb β ρ ψ χ hψ hχ hm hz [A,B] hL

theorem connected_limit (A B : Query) (hA : Continuous A.1.value) (hB : Continuous B.1.value)
    (ha : |A.2| ≤ D) (hb' : |B.2| ≤ D) :
    Tendsto (connected β ρ w (prepare ψ χ z v) A B) (𝓝[>] 0)
      (𝓝 ((‖z‖^2 * ‖v‖^2 * (value β ρ γ₁ A - value β ρ γ₂ A) *
        (value β ρ γ₁ B - value β ρ γ₂ B):ℝ):ℂ)) := by
  have one (Q : Query) (hc : Continuous Q.1.value) (ht : |Q.2| ≤ D) :
      Tendsto (moment β ρ w (prepare ψ χ z v) [Q]) (𝓝[>] 0)
        (𝓝 (mix z v (value β ρ γ₁ Q) (value β ρ γ₂ Q):ℂ)) := by
    have hQ : ∀ q ∈ [Q], Continuous q.1.value ∧ |q.2| ≤ D := by
      intro q hq
      rw [List.mem_singleton.mp hq]
      exact ⟨hc,ht⟩
    simpa only [classical,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      moment_limit hs hd w hb β ρ ψ χ hψ hχ hm hz [Q] hQ
  rw [← covariance hz,Complex.ofReal_sub,Complex.ofReal_mul (mix z v _ _)]
  exact (two_point hs hd w hb β ρ ψ χ hψ hχ hm hz A B hA hB ha hb').sub
    ((one A hA ha).mul (one B hB hb'))

/-- The same fixed shear operator, queried at independently chosen times. -/
theorem shear_limit {r t : ℝ} (hr : |r| ≤ D) (ht : |t| ≤ D) :
    Tendsto (connected β ρ w (prepare ψ χ z v)
      (Readout.detector a ρ j,r) (Readout.detector a ρ j,t)) (𝓝[>] 0)
      (𝓝 ((‖z‖^2 * ‖v‖^2 *
        (Readout.pointer u a γ₁ j r - Readout.pointer u a γ₂ j r) *
        (Readout.pointer u a γ₁ j t - Readout.pointer u a γ₂ j t):ℝ):ℂ)) := by
  have hh := connected_limit hs hd w hb β ρ ψ χ hψ hχ hm hz
    (Readout.detector a ρ j,r) (Readout.detector a ρ j,t)
    (Readout.continuous _ _ _) (Readout.continuous _ _ _) hr ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hm
  simp only [value,Readout.exact_reading q₁.segment w.pos β ρ j (hr.trans h₁),
    Readout.exact_reading q₂.segment w.pos β ρ j (hr.trans h₂),
    Readout.exact_reading q₁.segment w.pos β ρ j (ht.trans h₁),
    Readout.exact_reading q₂.segment w.pos β ρ j (ht.trans h₂)] at hh
  exact hh

#print axioms two_point
#print axioms connected_limit
#print axioms shear_limit
end ADM.Slice.Branch.History
