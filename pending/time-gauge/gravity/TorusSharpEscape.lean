import TorusSharpEscapeWave
import TorusSharpLaunch
import TorusAtlasTail

/-! # Localization and even optimal wave cost permit divergent sharp errors -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet
open NormalField (Op)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {h d : ℝ} {x : ↥neutral}

open AntiWick.Infinite (vacuum)
open AntiWick.Infinite.Packet.Charge (budget)
open AntiWick.Infinite.Packet.Cost (freq Within)
variable {α : Labels} {ψ : ℝ → ↥neutral} {ρ : TorusQuantum.Width} {z : ℝ → D}

/-- Both errors diverge in every homogeneous slot, for any choice of
centers, including the states' own expectations. -/
def Escapes (ρ : TorusQuantum.Width) (z : ℝ → D) : Prop :=
  ∀ (i : Fin 5) (a b : ℝ → ℂ),
    Tendsto (fun h => ‖(positionScale ρ h : ℂ) • j (Q i (z h)) -
      a h • j (z h)‖) (𝓝[>] 0) atTop ∧
    Tendsto (fun h => ‖(positionScale ρ h : ℂ)⁻¹ • j (P h i (z h)) -
      b h • j (z h)‖) (𝓝[>] 0) atTop

theorem escape_diverges (hp : Localized α ψ) (ρ : TorusQuantum.Width) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧ Escapes ρ z ∧
      ∀ h > 0, ‖j (z h) - ψ h‖ ≤ h ∧ WaveLe (j (z h)) (ψ h) := by
  obtain ⟨z,hz,he⟩ := escape_wave hp ρ (fun h => h⁻¹)
  refine ⟨z,hz,?_,fun h hh => ⟨(he h hh).1,(he h hh).2.1⟩⟩
  intro i a b
  constructor
  · refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ((he h hh).2.2 i (a h) (b h)).1.le
  · refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ((he h hh).2.2 i (a h) (b h)).2.le

/-- The counterexample cannot be a projected coherent initialization.
Indeed the latter would have vanishing centered errors. -/
theorem Escapes.not_initialized (he : Escapes ρ z) (α : Labels) :
    ¬ Initialized α (fun h => j (z h)) := by
  intro hp
  obtain ⟨q,p,hg,hq,_⟩ := initialized_launch hp ρ 0
  obtain ⟨h,hh,hsmall,hlarge⟩ :=
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
      ((hq.eventually (gt_mem_nhds zero_lt_one)).and
        ((he 0 (fun _ => (Osgood.shearX ρ (α (mode 0)) : ℂ)) (fun _ => 0)).1.eventually
          (eventually_gt_atTop 1)))).exists
  have eq : q h = j (Q 0 (z h)) :=
    graph_unique (Q_sym 0) (hg h hh).1 (graph_mem _ _)
  rw [eq] at hsmall
  exact (lt_asymm hsmall hlarge)

/-- A unit family converging in norm to the physical vacuum with *only*
zero-frequency basis support, yet with all ten sharp errors divergent. -/
theorem escape_vacuum (ρ : TorusQuantum.Width) :
    ∃ z : ℝ → D, Localized 0 (fun h => j (z h)) ∧ Escapes ρ z ∧
      Tendsto (fun h => j (z h)) (𝓝[>] 0) (𝓝 vacuum) ∧
      ∀ h > 0, ∀ μ, (j (z h)).val μ ≠ 0 → OnlyShear μ ∧ budget freq (h,μ) = 0 := by
  obtain ⟨z,hz,he,hw⟩ := escape_diverges vacuum_localized ρ
  refine ⟨z,hz,he,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hw h hh).1
  · intro h hh μ hμ
    have hs : OnlyShear μ := by
      rcases (hw h hh).2.support hμ with hs|hv
      · exact hs
      · have hu : μ = 0 := Classical.byContradiction fun hn => hv (Escape.vacuum_off hn)
        simp [hu,OnlyShear]
    exact ⟨hs,hs.freq_zero h⟩

/-- Even the optimal hard linear-frequency cap can be imposed. This
conclusion concerns the frequency cap alone, with no particle-number cap. -/
theorem escape_optimal (ha : Cost.HasFirst α) (ρ : TorusQuantum.Width) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧ Escapes ρ z ∧
      Within (fun h => j (z h)) (Cost.minimum α) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ, (j (z h)).val μ ≠ 0 →
        budget freq (h,μ) ≤ Cost.minimum α := by
  obtain ⟨φ,hφ,_,_,hφc⟩ := Cost.endpoint ha
  obtain ⟨z,hz,he,hw⟩ := escape_diverges hφ ρ
  refine ⟨z,hz,he,within_of_waveLe (fun _ hh => (hw _ hh).2)
    (Cost.caps_within hφ hφc),?_⟩
  filter_upwards [self_mem_nhdsWithin,hφc] with h hh hc
  exact (hw h hh).2.cap (Cost.minimum_nonneg _) (fun μ hμ => (hc μ hμ).2)

/-- The counterexample is arbitrarily close to any projected preparation
of the actual chart, at exactly the same classical label. -/
theorem chart_escape {β : ScaleTT.Frame} {q₀ p₀ : TorusAtlas.Coord}
    (hp : Initialized (Chart.canonical β ρ q₀ p₀) ψ) :
    ∃ z : ℝ → D, Localized (Chart.canonical β ρ q₀ p₀) (fun h => j (z h)) ∧
      (∀ h > 0, ‖j (z h) - ψ h‖ ≤ h ∧ WaveLe (j (z h)) (ψ h)) ∧
      ∀ i, (∀ h > 0, (j (z h),j (Q i (z h))) ∈ graph (Q i) ∧
        (j (z h),j (P h i (z h))) ∈ graph (P h i)) ∧
        Tendsto (fun h => ‖(positionScale ρ h : ℂ) • j (Q i (z h)) -
          (q₀.1 i : ℂ) • j (z h)‖) (𝓝[>] 0) atTop ∧
        Tendsto (fun h => ‖(positionScale ρ h : ℂ)⁻¹ • j (P h i (z h)) -
          (p₀.1 i : ℂ) • j (z h)‖) (𝓝[>] 0) atTop := by
  obtain ⟨z,hz,he,hw⟩ := escape_diverges hp.localized ρ
  exact ⟨z,hz,hw,fun i => ⟨fun h _ => ⟨graph_mem _ _,graph_mem _ _⟩,
    he i (fun _ => q₀.1 i) (fun _ => p₀.1 i)⟩⟩

/-- Every vacuum point of the constrained chart admits two preparations
at vanishing norm distance and with the same bounded-test limit. -/
theorem escape_atlas {s c : ℝ} (u : TorusAtlas.Atlas s c) {d : TorusAtlas.State}
    (hd : TorusAtlas.Ball s u.t d) (hv : LatticeExact.Vacuum c (u.z d) (u.W d))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ (ψ : ℝ → ↥neutral) (z : ℝ → D), Initialized (Chart.canonical β ρ d.2.1 d.2.2) ψ ∧
      Localized (Chart.canonical β ρ d.2.1 d.2.2) (fun h => j (z h)) ∧ Escapes ρ z ∧
      ∀ h > 0, ‖j (z h) - ψ h‖ ≤ h ∧ WaveLe (j (z h)) (ψ h) := by
  obtain ⟨ψ,hψ⟩ := Chart.prepare β ρ u hd hv
  obtain ⟨z,hz,he,hw⟩ := escape_diverges hψ.localized ρ
  exact ⟨ψ,z,hψ,hz,he,hw⟩

/-- An explicit constrained datum exciting all five shears and every
standing mode. See `Atlas.all_modes` and `Atlas.all_shears`. -/
theorem escape_tail {s c : ℝ} (u : TorusAtlas.Atlas s c)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ (ψ : ℝ → ↥neutral) (z : ℝ → D),
      Initialized (Chart.canonical β ρ u.tail.2.1 u.tail.2.2) ψ ∧
      Localized (Chart.canonical β ρ u.tail.2.1 u.tail.2.2) (fun h => j (z h)) ∧ Escapes ρ z ∧
      ∀ h > 0, ‖j (z h) - ψ h‖ ≤ h ∧ WaveLe (j (z h)) (ψ h) :=
  escape_atlas u u.tail_inside u.tail_vacuum β ρ

#print axioms escape
#print axioms escape_atlas
#print axioms escape_tail
#print axioms escape_diverges
#print axioms Escapes.not_initialized
#print axioms escape_vacuum
#print axioms escape_optimal
#print axioms chart_escape

end ADM.Quantum.Sharp.Free
