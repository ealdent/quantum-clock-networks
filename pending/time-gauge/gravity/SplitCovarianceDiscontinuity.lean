import SplitCovarianceSector

/-! # A continuous spatial action cannot contain even one sharp Gaussian volume -/
noncomputable section
namespace ADM.Split.Finite.GNS
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Moment (V variance avg_strict)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : R → H ≃ₗᵢ[ℂ] H} {ρ : Volume} {E : K →ₗᵢ[ℂ] H}

/-- Even one embedded sector is incompatible with a strongly continuous
implementation for a path that moves its volume. -/
theorem Contains.discontinuous (h : Contains G ρ E) (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (path : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (φ : Coordinates) (z : R → ℂ),
      ρ.val ≠ φ.J * φ.σ ρ.val ∧ (∀ f, ‖z f‖ = 1) ∧
      ∀ f x, U t (G f x) = z f • G (φ.lapse f) (U t x)) {x : K} (hx : x ≠ 0) :
    ¬ Tendsto (fun t => U t (E x)) (𝓝[>] 0) (𝓝 (E x)) := by
  intro hc
  have ha : Tendsto (fun t => ⟪E x,U t (E x)⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 ⟪E x,E x⟫_ℂ) :=
    tendsto_const_nhds.inner hc
  have he : Tendsto (fun t => ⟪E x,U t (E x)⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [path] with t ht
    obtain ⟨φ,z,hv,hz,k⟩ := ht
    exact (h.escape φ hv (U t) z hz k x x).symm
  exact hx (E.injective ((inner_self_eq_zero.mp (tendsto_nhds_unique ha he)).trans
    (map_zero _).symm))

namespace Stretch
variable {a : ℝ}

theorem moved (ρ : Volume) (ha : |a| < 1) (hne : a ≠ 0) :
    ρ.val ≠ (coords ha).J * (coords ha).σ ρ.val := by
  intro h
  have e := congrArg (eval (0 : Point)) h
  have e₀ : φ a 0 = 0 := by
    rw [φ_apply]
    simp
  change eval 0 ρ.val = eval 0 (J a * σ ha ρ.val) at e
  rw [map_mul,J_eval,σ_eval,e₀] at e
  simp only [Pi.zero_apply,Real.cos_zero,mul_one] at e
  apply hne
  exact (mul_right_cancel₀ (ρ.pos 0).ne' (show a * eval 0 ρ.val = 0 * eval 0 ρ.val by
    linarith))

theorem sharp_no_continuity (h : Contains G ρ E) (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (hu : ∀ a : ℝ, ∀ ha : |a| < 1, ∀ f x, U a (G f x) =
      G ((coords ha).lapse f) (U a x)) {x : K} (hx : x ≠ 0) :
    ¬ Tendsto (fun t => U t (E x)) (𝓝[>] 0) (𝓝 (E x)) := by
  refine h.discontinuous U ?_ hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have hp : 0 < t := ht
  have ha : |t| < 1 := by rw [abs_of_pos hp]; exact ht'
  exact ⟨coords ha,fun _ => 1,moved ρ ha hp.ne',fun _ => norm_one,
    fun f y => by rw [one_smul]; exact hu t ha f y⟩

end Stretch

#print axioms Contains.discontinuous
#print axioms Stretch.moved
#print axioms Stretch.sharp_no_continuity

end ADM.Split.Finite.GNS
