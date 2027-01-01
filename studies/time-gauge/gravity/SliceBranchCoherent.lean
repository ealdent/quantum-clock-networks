import SliceBranchCoherentPhase
import SliceBranchRealize

/-! # An interference readout on the actual neutral packet space -/
noncomputable section
namespace ADM.Slice.Branch.Coherent
open Filter Set
open scoped Topology InnerProductSpace
open Quantum
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (packetState clockU)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}
variable (hs : Split q₁ q₂ D) (hD : 0 ≤ D)
variable (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ)
include hs hD w hb hψ hχ

/-- Uniform over the phase origin. Choosing it from the actual overlap
also gives an exactly orthogonal pair, already at each sufficiently small h. -/
theorem packets :
    ∀ ε > 0, ε ≤ (1:ℝ)/16 → ∀ᶠ h in 𝓝[>] (0:ℝ),
      let x := ψ h
      let y := χ h
      let P := Sharp.projection a ρ j p₁ p₂ h
      (∀ ζ : ℂ, ‖ζ‖ = 1 → Contrast P (plus x (ζ • y)) (minus x (ζ • y)) ε) ∧
      let u := plus x (align x y • y)
      let v := minus x (align x y • y)
      Contrast P u v ε ∧ ⟪u,v⟫_ℂ = 0 ∧ select u v = 0 ∧ born (select u) v = 0 := by
  intro ε he hu
  obtain ⟨hl,hr⟩ := hs w hb β ρ ψ χ hψ hχ
  filter_upwards [self_mem_nhdsWithin,hl ε he,hr ε he] with h hh h₁ h₂
  have hz : |(0:ℝ)| ≤ D := by rwa [abs_zero]
  have hp := (le_abs_self _).trans (h₁ 0 hz).le
  have hn := (le_abs_self _).trans (h₂ 0 hz).le
  simp only [packetState,clockU,add_zero,TorusUnitary.Path.evolve_self] at hp hn
  have hx := hψ.unit h hh
  have hy := hχ.unit h hh
  have hP := Sharp.is_projection a ρ j p₁ p₂ h
  exact ⟨all_phases hP hx hy hp hn hu,aligned hP hx hy hp hn hu⟩

/-- For the two original relative signs no phase calibration is needed
to attain limiting contrast one and maximal commutator norm. -/
theorem limit :
    let x := fun h => plus (ψ h) (χ h)
    let y := fun h => minus (ψ h) (χ h)
    let A := fun h => select (x h)
    let P := fun h => Sharp.projection a ρ j p₁ p₂ h
    (∀ᶠ h in 𝓝[>] (0:ℝ), ‖x h‖ = 1 ∧ ‖y h‖ = 1 ∧ IsStarProjection (A h) ∧
      ¬ Commute (A h) (P h)) ∧
    (∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ L : End, Commute L (P h) → ‖L‖ ≤ 1 →
      ‖⟪x h,L (x h)⟫_ℂ - ⟪y h,L (y h)⟫_ℂ‖ < δ) ∧
    Tendsto (fun h => born (A h) (x h) - born (A h) (y h)) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun h => ‖A h * P h - P h * A h‖) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  have ready (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧ 8*ε < δ ∧
        Contrast (Sharp.projection a ρ j p₁ p₂ h) (plus (ψ h) (χ h)) (minus (ψ h) (χ h)) ε := by
    let ε := min (1/16) (δ/10)
    have he : 0 < ε := lt_min (by norm_num) (by positivity)
    have hu : ε ≤ 1/16 := min_le_left _ _
    have hb' : 8*ε < δ := by
      have hi : ε ≤ δ/10 := min_le_right _ _
      linarith only [hi,hd]
    filter_upwards [packets hs hD w hb β ρ ψ χ hψ hχ ε he hu] with h hh
    exact ⟨ε,he,hu,hb',by simpa only [one_smul] using hh.1 1 norm_one⟩
  refine ⟨?_,?_,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [ready 1 one_pos] with h hh
    obtain ⟨_,_,_,_,ha⟩ := hh
    exact ⟨ha.unit,ha.other,ha.projector,ha.obstruction⟩
  · intro δ hd
    filter_upwards [ready δ hd] with h hh L hc hl
    obtain ⟨_,_,_,he,ha⟩ := hh
    exact (ha.gap L hc hl).trans_lt he
  · intro δ hd
    filter_upwards [ready δ hd] with h hh
    obtain ⟨ε,he,hu,hg,ha⟩ := hh
    rw [Real.dist_eq,ha.accept,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_nonneg (show 0 ≤ born (select (plus (ψ h) (χ h))) (minus (ψ h) (χ h)) by
        rw [select_born ha.unit]; positivity)]
    refine ha.reject.trans_lt ?_
    linarith only [mul_le_mul_of_nonneg_right hu he.le,hg,he]
  · intro δ hd
    filter_upwards [ready δ hd] with h hh
    obtain ⟨ε,he,_,hg,ha⟩ := hh
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ha.upper)]
    linarith only [ha.lower,he,hg]

#print axioms packets
#print axioms limit
end ADM.Slice.Branch.Coherent
