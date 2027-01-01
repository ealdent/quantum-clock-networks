import GowdyVolumeGraphDivergence
import GowdyVolumeGraphBand

/-! # Quantitative escape of bounded graph states

On physical states an L² bound for the full generator forces escape
even from an interval growing linearly in the number of spatial sites.
This statement allows the state and the signed-scale distribution to
change at every refinement.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 3000

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ hbar b : ι → ℝ}

open History MeasureTheory

private theorem rate_small {R x y : ℝ} (hR : 0 < R) (hx : 0 ≤ x)
    (h : 5*R^2*x ≤ 4*R*y) : R*x ≤ y := by
  apply (mul_le_mul_iff_right₀ (show 0 < 4*R by positivity)).mp
  linarith only [h,mul_nonneg (sq_nonneg R) hx]

private theorem rate_large {D K x y : ℝ} (hK : 0 < K) (hD : 0 < D) (hx : 1/2 ≤ x)
    (h : D*x ≤ 4*K*y) : D/(8*K) ≤ y := by
  apply (div_le_iff₀ (by positivity : 0 < 8*K)).mpr
  linarith only [h,mul_le_mul_of_nonneg_left hx hD.le]

variable [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ)
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) (hbar i)

theorem Refines.graph_lower (h : Refines l N m δ hbar b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ K : ℝ, 0 < K →
      5*K^2 ≤ (N i:ℝ)^2*c → ∀ X Y : Kin (fixed (A i)),
        FullGraph (physical (A i)) (b i) X Y →
          (N i:ℝ)^2*c * ‖band K X‖ ≤ 4*K * ‖Y‖ := by
  obtain ⟨c,hc,he⟩ := h.signed_lower η
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with i hi
  intro K hK hsmall X Y hg
  have hn : 0 < (N i:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact hg.band_scale hK (by positivity) hsmall hi

theorem Refines.graph_linear (h : Refines l N m δ hbar b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ X Y : Kin (fixed (A i)),
      FullGraph (physical (A i)) (b i) X Y →
        ρ * (N i:ℝ) * ‖band (ρ * (N i:ℝ)) X‖ ≤ ‖Y‖ := by
  obtain ⟨c,hc,he⟩ := h.graph_lower η
  let ρ := Real.sqrt (c/5)
  have hp : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hv : ρ^2 = c/5 := Real.sq_sqrt (by positivity)
  refine ⟨ρ,hp,?_⟩
  filter_upwards [he] with i hi
  intro X Y hg
  have hn : 0 < (N i:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hr : 0 < ρ * (N i:ℝ) := by positivity
  have hx : 5*(ρ*(N i:ℝ))^2 = (N i:ℝ)^2*c := by rw [mul_pow,hv]; ring
  have hb := hi _ hr hx.le X Y hg
  rw [← hx] at hb
  exact rate_small hr (norm_nonneg _) hb

theorem Refines.escape (h : Refines l N m δ hbar b)
    {X Y : ∀ i, Kin (fixed (A i))}
    (hg : ∀ᶠ i in l, FullGraph (physical (A i)) (b i) (X i) (Y i))
    (hy : ∃ B : ℝ, ∀ᶠ i in l, ‖Y i‖ ≤ B) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun i => ‖band (ρ * (N i:ℝ)) (X i)‖) l (𝓝 0) := by
  obtain ⟨ρ,hp,he⟩ := h.graph_linear η
  obtain ⟨B,hB⟩ := hy
  refine ⟨ρ,hp,?_⟩
  have hn : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.sites
  have hm : Tendsto (fun i => ρ * (N i:ℝ)) l atTop := hn.const_mul_atTop hp
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a := B) hm)
  filter_upwards [hg,he,hB] with i hi hl hb
  have hn' : 0 < (N i:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact (le_div_iff₀ (show 0 < ρ * (N i:ℝ) by positivity)).mpr
    ((mul_comm _ _).le.trans ((hl _ _ hi).trans hb))

theorem Refines.escape_compact (h : Refines l N m δ hbar b)
    {X Y : ∀ i, Kin (fixed (A i))}
    (hg : ∀ᶠ i in l, FullGraph (physical (A i)) (b i) (X i) (Y i))
    (hy : ∃ B : ℝ, ∀ᶠ i in l, ‖Y i‖ ≤ B) (K : ℝ) :
    Tendsto (fun i => ‖band K (X i)‖) l (𝓝 0) := by
  obtain ⟨ρ,hp,he⟩ := h.escape η hg hy
  have hn : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.sites
  have hm : Tendsto (fun i => ρ * (N i:ℝ)) l atTop := hn.const_mul_atTop hp
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ he
  filter_upwards [hm.eventually (eventually_ge_atTop K)] with i hi
  exact band_mono hi (X i)

/-- A bounded mean absolute signed scale forces at least quadratic growth
of the norm of the full generator. -/
theorem Refines.moment_growth (h : Refines l N m δ hbar b)
    {X Y : ∀ i, Kin (fixed (A i))}
    (hg : ∀ᶠ i in l, FullGraph (physical (A i)) (b i) (X i) (Y i))
    (hu : ∀ᶠ i in l, ‖X i‖ = 1)
    (hm : ∀ᶠ i in l, Integrable (fun k => |k| * ‖X i k‖^2))
    (hb : ∃ B : ℝ, ∀ᶠ i in l, (∫ k, |k| * ‖X i k‖^2) ≤ B) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in l, (N i:ℝ)^2*d ≤ ‖Y i‖ := by
  obtain ⟨c,hc,he⟩ := h.graph_lower η
  obtain ⟨B,hB⟩ := hb
  let K := 2 * max 1 B
  have hK : 0 < K := by unfold K; positivity
  have hv : B ≤ K/2 := by unfold K; linarith only [le_max_right (1:ℝ) B]
  have hn : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.sites
  have hd : Tendsto (fun i => (N i:ℝ)^2*c) l atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).atTop_mul_const hc
  refine ⟨c/(8*K),by positivity,?_⟩
  filter_upwards [he,hg,hu,hm,hB,hd.eventually (eventually_ge_atTop (5*K^2))]
    with i hi hi' h₁ h₂ h₃ h₄
  have hn' : 0 < (N i:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_div_assoc]
  exact rate_large hK (by positivity) (band_half hK (X i) h₁ h₂ (h₃.trans hv))
    (hi K hK h₄ (X i) (Y i) hi')

theorem Refines.moment_diverges (h : Refines l N m δ hbar b)
    {X Y : ∀ i, Kin (fixed (A i))}
    (hg : ∀ᶠ i in l, FullGraph (physical (A i)) (b i) (X i) (Y i))
    (hu : ∀ᶠ i in l, ‖X i‖ = 1)
    (hm : ∀ᶠ i in l, Integrable (fun k => |k| * ‖X i k‖^2))
    (hb : ∃ B : ℝ, ∀ᶠ i in l, (∫ k, |k| * ‖X i k‖^2) ≤ B) :
    Tendsto (fun i => ‖Y i‖) l atTop := by
  obtain ⟨d,hd,he⟩ := h.moment_growth η hg hu hm hb
  have hn : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.sites
  exact tendsto_atTop_mono' l he (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).atTop_mul_const hd)

#print axioms Refines.graph_lower
#print axioms Refines.graph_linear
#print axioms Refines.escape
#print axioms Refines.escape_compact
#print axioms Refines.moment_growth
#print axioms Refines.moment_diverges

end ADM.Gowdy.VolumeGraph
