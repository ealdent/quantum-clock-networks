import SliceHolonomyCostJoint

/-! # Detecting the cost on surfaces uniformly close to the initial slice -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open scoped Topology ContDiff InnerProductSpace Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {G : ℝ → X → Op W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

private theorem pick_radius (R : ℝ) (hσ : 2*R*σ < c) :
    ∃ α > (0:ℝ), 2*R*σ + 2*R*R*(4*π*α)^3 < c := by
  have hz : Continuous (fun a : ℝ => 2*R*σ + 2*R*R*(4*π*a)^3) := by fun_prop
  have hm : ∀ᶠ a : ℝ in 𝓝[>] 0, 2*R*σ + 2*R*R*(4*π*a)^3 < c :=
    ((hz.tendsto 0).eventually (gt_mem_nhds (by simpa using hσ))).filter_mono
      nhdsWithin_le_nhds
  exact ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and hm).exists

private theorem scales {α L δ : ℝ} (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hk : 0 < k) (r : ℝ) :
    ∀ᶠ t in 𝓝[≠] r, 0 < scale r t ∧ α*scale r t ≤ 1/(4*π) ∧
      |t-r| ≤ k*(α*scale r t) ∧ |t-r| ≤ L*(scale r t)^2 ∧ L*(scale r t)^2 ≤ δ := by
  have hs := scale_limit r
  have h₁ : ∀ᶠ t in 𝓝 r, α*scale r t < 1/(4*π) :=
    (hs.const_mul α).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  have h₂ : ∀ᶠ t in 𝓝 r, scale r t ^ 2 < k*α :=
    (hs.pow 2).eventually (gt_mem_nhds (by rw [zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity))
  have h₃ : ∀ᶠ t in 𝓝 r, scale r t < L := hs.eventually (gt_mem_nhds hL)
  have h₄ : ∀ᶠ t in 𝓝 r, L*scale r t^2 < δ :=
    ((hs.pow 2).const_mul L).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [self_mem_nhdsWithin,(h₁.and (h₂.and (h₃.and h₄))).filter_mono nhdsWithin_le_nhds]
    with t hne ht
  have h := scale_pos (show t ≠ r from hne)
  refine ⟨h,ht.1.le,?_,?_,ht.2.2.2.le⟩
  · rw [← scale_pow r t,pow_succ,← mul_assoc k α]
    exact mul_le_mul_of_nonneg_right ht.2.1.le h.le
  · rw [← scale_pow r t,pow_succ',mul_comm L,mul_comm (scale r t)]
    exact mul_le_mul_of_nonneg_left ht.2.2.1.le (sq_nonneg _)

namespace Patch
variable (p : Patch F T M v w b k R)
include p

/-- Any fixed slope below c/(2R) is forced eventually. The witness has
half-chord at least α |t-r|^(1/3) and has a realizing surface uniformly
within L |t-r|^(2/3) of the original horizontal jet. -/
theorem shrinking (H : SmoothFamily F) (hp : Periodic F spatial)
    (g : Response G c D) (hr : |r-b| < k) (hr' : |r| < D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x)
    (hσ : 0 ≤ σ) (hσ' : σ < c / (2*R)) :
    ∃ α L : ℝ, 0 < α ∧ 0 < L ∧ ∀ᶠ t : ℝ in 𝓝[≠] r,
      ∀ y, compress J (meter F T M O v w t y) = G t y →
      ∃ z B, α*scale r t < chord z y ∧ |t-r| ≤ L*scale r t^2 ∧
        Joint F r t z y B (L*scale r t^2) ∧
        Charged F T M O v w k r t z y (σ * |t-r|) := by
  have hR := p.size
  obtain ⟨α,hα,hc⟩ := pick_radius R ((lt_div_iff₀' (by positivity)).mp hσ')
  let L := (π+2)/α
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨δ,hδ,hroom⟩ := LocalAction.Torus.margin H hp (p.fits _ hr).1
  have hD : ∀ᶠ t in 𝓝 r, |t| < D := continuous_abs.continuousAt.eventually (gt_mem_nhds hr')
  have hK : ∀ᶠ t in 𝓝 r, |t-b| < k :=
    (show Continuous (fun t : ℝ => |t-b|) by fun_prop).continuousAt.eventually (gt_mem_nhds hr)
  refine ⟨α,L,hα,hL,?_⟩
  filter_upwards [scales hα hL hδ p.speed r,(hD.and hK).filter_mono nhdsWithin_le_nhds]
    with t hs ht y hy
  obtain ⟨hu,ha,hk,hb,hδ'⟩ := hs
  have h₁ : 2*R*σ*|t-r| + 2*R*R*(4*π*(α*scale r t))^3 < c*|t-r| := by
    rw [← scale_pow r t]
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hc (pow_pos hu 3))
    ring
  obtain ⟨z,hz,hcost⟩ := p.scan g hr ht.2 hr'.le ht.1.le q m hx hy
    (mul_pos hα hu) ha hk (by positivity) h₁
  obtain ⟨B,hB⟩ := joint hδ hroom (mul_pos hα hu) hz (by positivity) hδ'
    (show (π+2)*|t-r| ≤ α*scale r t*(L*scale r t^2) by
      rw [← scale_pow r t]
      unfold L
      apply le_of_eq
      field_simp)
  rw [show 2*R*σ*|t-r| / (2*R) = σ * |t-r| by field_simp] at hcost
  exact ⟨z,B,hz,hb,hB,hcost⟩

#print axioms shrinking
end Patch
end ADM.Slice.Holonomy
