import TorusClipFlow
import TorusRay
import TorusRayEvolution

/-! # Neutral packets for finite sections of a full label function -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Filter Set
open LatticeCharge (Site)
open TorusQuantum (Mode)
open AntiWick.Infinite (embed AllMode neutral physical)
open AntiWick.Infinite.Ray (packet packet_unit packet_limit uniform_residual scalar_phase)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c a : ℝ} {u : Atlas s c} {r t : ℝ}

private def fill (S : Finset Site) (z : Labels) (y : Mode S → ℂ) : Labels :=
  Function.extend (embed S) y z

private theorem fill_embed (S : Finset Site) (z : Labels) (y : Mode S → ℂ) :
    fill S z y ∘ embed S = y :=
  funext ((embed S).injective.extend_apply y z)

private theorem fill_self (S : Finset Site) (z : Labels) :
    fill S z (z ∘ embed S) = z := by
  funext i
  by_cases h : ∃ j, embed S j = i
  · obtain ⟨j,rfl⟩ := h
    exact congrFun (fill_embed S z (z ∘ embed S)) j
  · exact Function.extend_apply' _ _ _ h

private theorem fill_continuous (S : Finset Site) (z : Labels) : Continuous (fill S z) := by
  refine continuous_pi fun i => ?_
  by_cases h : ∃ j, embed S j = i
  · obtain ⟨j,rfl⟩ := h
    simp only [fill,(embed S).injective.extend_apply]
    exact continuous_apply j
  · simp only [fill,Function.extend_apply' _ _ _ h]
    exact continuous_const

private theorem physical_eq {f g : Labels → ℝ} (e : f = g)
    (hf : Measurable f) (hg : Measurable g) {C : ℝ}
    (bf : ∀ z, |f z| ≤ C) (bg : ∀ z, |g z| ≤ C)
    (if' : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j) f)
    (ig : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j) g) :
    physical f hf bf if' = physical g hg bg ig := by
  subst g
  rfl

/-- The packet sequence is determined by the labels on the chosen section.
The radial limit may be given on the original full product label space. -/
theorem section_packet (S : Finset Site) (z : Labels) (hz : ∀ i, ‖z i‖ = 1)
    (g : Labels → ℝ) (hg : Measurable g) {C : ℝ} (bg : ∀ y, |g y| ≤ C)
    (ig : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j) g)
    (hd : ∀ y y' : Labels, y ∘ embed S = y' ∘ embed S → g y = g y')
    (L : ℝ) (hl : Tendsto (fun w : ℝ × Labels => g (w.1 • w.2))
      (atTop ×ˢ 𝓝 z) (𝓝 L)) :
    Tendsto (fun n => ‖physical g hg bg ig (packet (z ∘ embed S) n) -
      (L : ℂ) • packet (z ∘ embed S) n‖) atTop (𝓝 0) := by
  let f : (Mode S → ℂ) → ℝ := g ∘ fill S z
  have ef : AntiWick.Infinite.cylinder f = g :=
    funext fun y => hd _ _ (fill_embed S z (y ∘ embed S))
  have hf : Measurable f := by
    letI := AntiWick.Infinite.allMode_countable
    exact hg.comp (fill_continuous S z).measurable
  have bf : ∀ y, |f y| ≤ C := fun y => bg _
  have ih : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j)
      (AntiWick.Infinite.cylinder f) := by rw [ef]; exact ig
  have ht : Tendsto (fill S z) (𝓝 (z ∘ embed S)) (𝓝 z) := by
    simpa only [fill_self] using (fill_continuous S z).tendsto (z ∘ embed S)
  have hl' : Tendsto (fun w : ℝ × (Mode S → ℂ) => f (w.1 • w.2))
      (atTop ×ˢ 𝓝 (z ∘ embed S)) (𝓝 L) := by
    refine (hl.comp (tendsto_id.prodMap ht)).congr' ?_
    filter_upwards with w
    apply hd
    rw [fill_embed]
    exact congrArg (fun y => w.1 • y) (fill_embed S z w.2)
  have hp := packet_limit (z ∘ embed S) (fun i => hz _) f hf bf ih L hl'
  rw [physical_eq ef _ _ _ _ ih ig] at hp
  exact hp

#print axioms section_packet

end ADM.Quantum.TorusAtlas.Clip.Boundary
