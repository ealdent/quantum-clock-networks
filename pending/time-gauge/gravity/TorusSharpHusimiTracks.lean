import TorusSharpHusimiExact

/-! # Joint shear readout along the true interacting motion -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral law momentum analyze)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open Motion (Input label)
open Osgood (UniformZero packetState)
open AntiWick.Infinite.Packet (Initialized)
open Motion.Moving (Segment Corresponds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)

variable {X : ℝ → ℝ → ↥neutral} {T : ℝ} {γ : ℝ → Input} {ρ : TorusQuantum.Width}

theorem husimi_label (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (γ : ℝ → Input)
    (t : ℝ) (i : Fin 5) :
    label β ρ γ t (mode i) = husimiCenter ρ ((γ t).2.1.1 i) ((γ t).2.2.1 i) := by
  rw [label,AntiWick.Infinite.Packet.Chart.canonical_eq]
  simp only [mode,TorusAtlas.Clip.encode,AntiWick.Infinite.Packet.Chart.unitFrame,
    husimiCenter,mul_one]

theorem SharpTracks.husimi_integrable (ht : SharpTracks T γ ρ X)
    (β : ScaleTT.Frame) (i : Fin 5) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Integrable (husimiError i h (label β ρ γ t (mode i)) (X h t)) (law AllMode) := by
  obtain ⟨⟨Yq,hq,_⟩,⟨Yp,hp,_⟩⟩ := ht i
  rw [husimi_label]
  exact (Husimi.centered ρ hh (hq h hh t) (hp h hh t) _ _).1

/-- The resulting calibrated second moments converge uniformly in both time directions. -/
theorem SharpTracks.husimi (ht : SharpTracks T γ ρ X)
    (hx : ∀ h > 0, ∀ t, ‖X h t‖ = 1) (β : ScaleTT.Frame) (i : Fin 5) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ∫ z, husimiError i h (label β ρ γ t (mode i)) (X h t) z ∂law AllMode) := by
  obtain ⟨⟨Yq,hq,cq⟩,⟨Yp,hp,cp⟩⟩ := ht i
  intro ε hε
  let f := fun d : ℝ => ρ.val^2/2 * d^2 + 1/(2*ρ.val^2) * d^2 + d/2
  have hc : Continuous f := by unfold f; fun_prop
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hfδ⟩ := (hpos.and (hf.eventually (gt_mem_nhds hε))).exists
  change 0 < δ at hδ
  filter_upwards [cq δ hδ,cp δ hδ,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with h hq' hp' hh hd
  intro t ht'
  have eq := hq' t ht'
  have ep := hp' t ht'
  change 0 < h at hh
  change h < δ at hd
  rw [abs_norm] at eq ep
  rw [husimi_label,(husimi_exact hh (hx h hh t)
    (ρ:=ρ) (hq h hh t) (hp h hh t) _ _).2,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hfδ
  unfold f
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) eq.le 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ep.le 2)
      (by positivity))) (by linarith)

variable {β : ScaleTT.Frame} {s c a ε : ℝ} {u : Atlas s c} {w : Window u a}
  {ψ : ℝ → ↥neutral}

theorem moving_husimi (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hi : Initialized (label β ρ γ 0) ψ) (i : Fin 5) :
    UniformZero (𝓝[>] 0) T (fun h t => ∫ z,
      husimiError i h (label β ρ γ t (mode i)) (packetState β ρ w ψ h t) z ∂law AllMode) :=
  (sharp_tracks q hc hi).husimi
    (fun _ hh t => Osgood.packetState_norm (α := label β ρ γ) hi.localized hh t) β i

#print axioms SharpTracks.husimi_integrable
#print axioms SharpTracks.husimi
#print axioms moving_husimi

end ADM.Quantum.Sharp.Free
