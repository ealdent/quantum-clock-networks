import TorusPacketDiagonal

/-! # Concentration for the physical anti-Wick operator and the full Husimi law -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


variable {α : Labels} {ψ : ℝ → ↥neutral}

/-- Invariant events that miss a fixed neighborhood have vanishing mass.
This condition can also be applied to states of infinite support. -/
structure Localized (α : Labels) (ψ : ℝ → ↥neutral) : Prop where
  unit : ∀ h > 0, ‖ψ h‖ = 1
  control : ∀ U ∈ 𝓝 α, ∀ η > 0, ∀ᶠ h in 𝓝[>] 0, Controls U h η (ψ h)

theorem Initialized.localized (hp : Initialized α ψ) : Localized α ψ :=
  ⟨fun _ hh => hp.unit hh,hp.control⟩

/-- The phase-space coordinate read by a test on a raw coherent label. -/
def scaled (f : Labels → ℝ) (h : ℝ) (y : Labels) := f (Real.sqrt h • y)

theorem scaled_measurable {f : Labels → ℝ} (hf : Measurable f) (h : ℝ) :
    Measurable (scaled f h) :=
  hf.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).const_smul _)

theorem scaled_bound {f : Labels → ℝ} {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (h : ℝ) (y : Labels) : |scaled f h y| ≤ C := hb _

theorem scaled_invariant {f : Labels → ℝ} (hi : ∀ j : I, Invariant (component j) f)
    (h : ℝ) (j : I) : Invariant (component j) (scaled f h) := by
  intro t y
  have he : Real.sqrt h • turn (component j) t y =
      turn (component j) t (Real.sqrt h • y) := by
    funext i
    simp only [Pi.smul_apply,turn,mul_smul_comm]
  rw [scaled,he,hi j,scaled]

/-- The observable can depend on the semiclassical parameter, provided it
has a joint local limit in the physical variables. -/
theorem Localized.varying (hp : Localized α ψ)
    (f : ℝ → Labels → ℝ) (hf : ∀ h, Measurable (f h)) {C : ℝ}
    (hb : ∀ h y, |f h y| ≤ C) (hi : ∀ h, ∀ j : I, Invariant (component j) (f h)) (L : ℝ)
    (hl : ∀ ε > 0, ∃ U ∈ 𝓝 α, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y : Labels,
      Real.sqrt h • y ∈ U → |f h y - L| < ε) :
    Tendsto (fun h => ‖physical (f h) (hf h) (hb h) (hi h) (ψ h) - (L : ℂ) • ψ h‖)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U,hu,he⟩ := hl _ (half_pos hε)
  let η := (ε^2 - (ε/2)^2) / ((C+|L|)^2+1)
  have ht : 0 < ε^2 - (ε/2)^2 := by nlinarith [sq_pos_of_pos hε]
  have hη : 0 < η := div_pos ht (by positivity)
  have heq : ((C+|L|)^2+1) * η = ε^2 - (ε/2)^2 :=
    mul_div_cancel₀ _ (by positivity)
  filter_upwards [self_mem_nhdsWithin,hp.control U hu η hη,he] with h hh hct hx
  have hm := hct _ (Ray.miss_measurable (ε/2) L (hf h)) (Ray.miss_bound _ _ _)
    (Ray.invariant_miss _ _ _ (hi h)) (Ray.miss_nonneg _ _ _)
    (fun y hy => if_neg (not_le.mpr (hx y hy)))
  have hs := Ray.deviation (f h) (hf h) (hb h) (hi h) L (ε/2) (ψ h) (hp.unit h hh)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (hs.trans_lt ?_)
  apply add_lt_of_lt_sub_left
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_lt ?_
  linarith

variable (f : Labels → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
  (hi : ∀ j : I, Invariant (component j) f) (hc : ContinuousAt f α)

def observable (h : ℝ) := physical (scaled f h) (scaled_measurable hf h)
  (scaled_bound hb h) (scaled_invariant hi h)

include hc in
theorem Localized.limit (hp : Localized α ψ) :
    Tendsto (fun h => ‖observable f hf hb hi h (ψ h) - (f α : ℂ) • ψ h‖)
      (𝓝[>] 0) (𝓝 0) := by
  apply hp.varying (scaled f) (scaled_measurable hf) (scaled_bound hb) (scaled_invariant hi)
  intro ε hε
  refine ⟨f ⁻¹' Metric.ball (f α) ε,hc (Metric.ball_mem_nhds _ hε),?_⟩
  exact Eventually.of_forall fun _ _ h => by
    rw [← Real.dist_eq]
    exact h

include hc in
theorem Initialized.limit (hp : Initialized α ψ) :
    Tendsto (fun h => ‖observable f hf hb hi h (ψ h) - (f α : ℂ) • ψ h‖)
      (𝓝[>] 0) (𝓝 0) := hp.localized.limit f hf hb hi hc

/-- Expectation in the unrestricted product Husimi law of an exact
zero-character unit state. -/
def husimi (x : ↥neutral) (h : ℝ) (g : Labels → ℝ) :=
  ∫ y, g (Real.sqrt h • y) * ‖analyze AllMode x.val y‖^2 ∂law AllMode

theorem husimi_mass (x : ↥neutral) (h : ℝ) (hx : ‖x‖ = 1) :
    husimi x h (fun _ => 1) = 1 := by
  simp only [husimi,one_mul,resolution_sq,Submodule.norm_coe,hx,one_pow]

theorem husimi_eq (x : ↥neutral) (h : ℝ) :
    (husimi x h f : ℂ) = ⟪x,observable f hf hb hi h x⟫_ℂ :=
  (diagonal (scaled f h) (scaled_measurable hf h) (scaled_bound hb h) x.val).symm

include hf hb hi hc in
theorem Localized.husimi_limit (hp : Localized α ψ) :
    Tendsto (fun h => husimi (ψ h) h f) (𝓝[>] 0) (𝓝 (f α)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,(hp.limit f hf hb hi hc).eventually
    (gt_mem_nhds hε)] with h hh he
  have hu := hp.unit h hh
  have hs := norm_inner_le_norm (𝕜:=ℂ) (ψ h)
    (observable f hf hb hi h (ψ h) - (f α : ℂ) • ψ h)
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hu,one_mul,
    RCLike.ofReal_one,one_pow,mul_one,← husimi_eq,← Complex.ofReal_sub,
    Complex.norm_real] at hs
  rw [dist_eq_norm]
  exact hs.trans_lt he

include hf hb hi hc in
theorem Initialized.husimi_limit (hp : Initialized α ψ) :
    Tendsto (fun h => husimi (ψ h) h f) (𝓝[>] 0) (𝓝 (f α)) :=
  hp.localized.husimi_limit f hf hb hi hc

#print axioms Localized.varying
#print axioms Initialized.limit
#print axioms Initialized.husimi_limit

end ADM.Quantum.AntiWick.Infinite.Packet
