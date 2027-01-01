import SliceBranchMeterBase

/-! # A fixed meter with two separated proper-clock calibrations -/
noncomputable section
namespace ADM.Slice.Branch
open Filter Set
open scoped Topology InnerProductSpace
open Quantum
open Quantum.Motion
open Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Labels Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (signal reading_exact datum_momentum)
open Quantum.Osgood (UniformZero packetState shearP shearP_canonical)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000

variable {s c a p p₁ p₂ T ε T₁ T₂ ε₁ ε₂ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}


private theorem momentum_cont (q : Launch u a j p T ε γ) :
    ContinuousAt (fun t => (γ t).2.2.1 j) 0 := by
  have hγ : ContinuousAt γ 0 := (q.clock.ode 0 q.clock.start).continuousAt
  exact (continuous_apply j).continuousAt.comp hγ.snd.snd.fst

private theorem ramp_cont (q : Launch u a j p T ε γ) (p₁ p₂ : ℝ) :
    ContinuousAt (fun t => ramp p₁ p₂ ((γ t).2.2.1 j)) 0 := by
  have hc : Continuous (ramp p₁ p₂) := by unfold ramp; fun_prop
  exact hc.continuousAt.comp (momentum_cont q)

/-- The two plateau conditions are checked at the initial momenta, then
continued along the actual solutions. No ordering of the kicks is assumed. -/
theorem plateaus (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (hp : p₁ ≠ p₂) :
    ∃ D : ℝ, 0 < D ∧ D ≤ min T₁ T₂ ∧ ∀ t : ℝ, |t| ≤ D →
      flag p₁ p₂ ((γ₁ t).2.2.1 j) = 1 ∧ flag p₁ p₂ ((γ₂ t).2.2.1 j) = -1 := by
  have h₁ : 1 < ramp p₁ p₂ ((γ₁ 0).2.2.1 j) := by
    rw [q₁.clock.initial,datum_momentum,ramp,div_self (sub_ne_zero.mpr hp)]
    norm_num
  have h₂ : ramp p₁ p₂ ((γ₂ 0).2.2.1 j) < 0 := by
    rw [q₂.clock.initial,datum_momentum,ramp,sub_self,zero_div]
    norm_num
  have ht : ∀ᶠ t in 𝓝 (0:ℝ),
      flag p₁ p₂ ((γ₁ t).2.2.1 j) = 1 ∧ flag p₁ p₂ ((γ₂ t).2.2.1 j) = -1 := by
    filter_upwards [(ramp_cont q₁ p₁ p₂).eventually (lt_mem_nhds h₁),
      (ramp_cont q₂ p₁ p₂).eventually (gt_mem_nhds h₂)] with t h₁' h₂'
    rw [flag,flag,Real.smoothTransition.one_of_one_le h₁'.le,
      Real.smoothTransition.zero_of_nonpos h₂'.le]
    norm_num
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min (min T₁ T₂) (r/2),lt_min (lt_min q₁.duration q₂.duration) (half_pos hr),
    min_le_left _ _,fun t ht' => ?_⟩
  apply h
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  exact ((le_min_iff.mp ht').2).trans_lt (half_lt_self hr)

private theorem strong_on (q : Launch u a j p T ε γ) (hD : D ≤ T)
    {r : ℝ} (hf : ∀ t : ℝ, |t| ≤ D → flag p₁ p₂ ((γ t).2.2.1 j) = r)
    (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ψ : ℝ → ↥neutral) (hp : Localized (label β ρ γ 0) ψ) :
    UniformZero (𝓝[>] 0) D (fun h t =>
      ‖meter a ρ j p₁ p₂ h (packetState β ρ w ψ h t) -
        ((r/2 + Readout.pointer u a γ j t/2 : ℝ) : ℂ) • packetState β ρ w ψ h t‖) := by
  obtain ⟨_,_,v⟩ := q.segment.propagation w hb β ρ
  intro δ hδ
  filter_upwards [(v ψ hp).2.2.2.1 _ (continuous a ρ j p₁ p₂) δ hδ] with h hh t ht
  have he := exact_reading q w β ρ p₁ p₂ (ht.trans hD)
  rw [hf t ht] at he
  rw [← he]
  exact hh t (ht.trans hD)

/-- The interval works for both launches and for every localized packet
family. The same operator is used on both, without time or state input. -/
theorem strong (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (hp : p₁ ≠ p₂) :
    ∃ D : ℝ, 0 < D ∧ D ≤ min T₁ T₂ ∧
      (∀ (w : Window u a) (_ : WaveBounds u a) (β : ScaleTT.Frame)
        (ρ : TorusQuantum.Width) (ψ : ℝ → ↥neutral),
        Localized (label β ρ γ₁ 0) ψ → UniformZero (𝓝[>] 0) D (fun h t =>
          ‖meter a ρ j p₁ p₂ h (packetState β ρ w ψ h t) -
            ((1/2 + Readout.pointer u a γ₁ j t/2 : ℝ) : ℂ) • packetState β ρ w ψ h t‖)) ∧
      (∀ (w : Window u a) (_ : WaveBounds u a) (β : ScaleTT.Frame)
        (ρ : TorusQuantum.Width) (ψ : ℝ → ↥neutral),
        Localized (label β ρ γ₂ 0) ψ → UniformZero (𝓝[>] 0) D (fun h t =>
          ‖meter a ρ j p₁ p₂ h (packetState β ρ w ψ h t) -
            ((-1/2 + Readout.pointer u a γ₂ j t/2 : ℝ) : ℂ) • packetState β ρ w ψ h t‖)) := by
  obtain ⟨D,hpos,hD,hf⟩ := plateaus q₁ q₂ hp
  exact ⟨D,hpos,hD,
    strong_on q₁ (le_min_iff.mp hD).1 (fun t ht => (hf t ht).1),
    strong_on q₂ (le_min_iff.mp hD).2 (fun t ht => (hf t ht).2)⟩

/-- Even two different allowed times stay on separated readout bands. -/
theorem gap (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (w : Window u a) {t₁ t₂ : ℝ} (h₁ : |t₁| ≤ T₁) (h₂ : |t₂| ≤ T₂) :
    3/4 ≤ (1/2 + Readout.pointer u a γ₁ j t₁/2) -
      (-1/2 + Readout.pointer u a γ₂ j t₂/2) := by
  linarith only [(abs_le.mp (pointer_bound q₁ w h₁)).1,
    (abs_le.mp (pointer_bound q₂ w h₂)).2]

#print axioms plateaus
#print axioms strong
#print axioms gap
end ADM.Slice.Branch
