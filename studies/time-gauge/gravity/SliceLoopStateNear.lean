import SliceLoopStateScan

/-! # A single input and witnesses on shrinking surfaces -/
noncomputable section
namespace ADM.Slice.Holonomy.State
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open ContinuousLinearMap (adjoint)
open scoped Topology ContDiff InnerProductSpace InnerProduct Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {ξ : W} {u : E} {G : ℝ → Op W} {U : Set W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

/-- No time-dependent state selection. A single spatial site z at each
test time works for every joint surface, and a small such surface exists. -/
def Witness (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (v w : X) (r t : ℝ) (u : E) (y : X) (α L σ : ℝ) : Prop :=
  ∃ z, α * scale r t < chord z y ∧ |t-r| ≤ L*scale r t^2 ∧
    (∃ B, Joint F r t z y B (L*scale r t^2)) ∧
    ∀ B ∈ EU F spatial, ∀ i j, B i = (r,z) → B j = (t,y) →
      σ*‖u‖*|t-r| < error T r B t u ∨
      σ*‖u‖*|t-r| < error T r B t (observed F T M v w r r z u)

/-- First choose a small exclusion coefficient. All remaining timescale
inequalities follow on the same punctured neighborhood. -/
private theorem scales {δ : ℝ} (hδ : 0 < δ) (hk : 0 < k) (r R : ℝ)
    (hs : 2*R*(1+R)*σ < c) :
    ∃ α L : ℝ, 0 < α ∧ 0 < L ∧ ∀ᶠ t : ℝ in 𝓝[≠] r,
      0 < scale r t ∧ α*scale r t ≤ 1/(4*π) ∧ |t-r| ≤ k*(α*scale r t) ∧
      |t-r| ≤ L*scale r t^2 ∧ L*scale r t^2 < δ ∧
      (π+2)*|t-r| ≤ (α*scale r t)*(L*scale r t^2) ∧
      2*R*(1+R)*σ*|t-r| + 2*R*R*(4*π*(α*scale r t))^3 ≤ c*|t-r| := by
  have hz : Continuous (fun a : ℝ => 2*R*(1+R)*σ + 2*R*R*(4*π*a)^3) := by fun_prop
  have hm : ∀ᶠ a : ℝ in 𝓝[>] 0, 2*R*(1+R)*σ + 2*R*R*(4*π*a)^3 < c :=
    ((hz.tendsto 0).eventually (gt_mem_nhds (by simpa using hs))).filter_mono nhdsWithin_le_nhds
  obtain ⟨α,hα,hc⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and hm).exists
  let L := (π+2)/α
  have hL : 0 < L := by unfold L; positivity
  have hh := scale_limit r
  have h₁ := (hh.const_mul α).eventually
    (gt_mem_nhds (show α*0 < 1/(4*π) by rw [mul_zero]; positivity))
  have h₂ := (hh.pow 2).eventually
    (gt_mem_nhds (show (0:ℝ)^2 < k*α by rw [zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity))
  have h₃ := hh.eventually (gt_mem_nhds hL)
  have h₄ := ((hh.pow 2).const_mul L).eventually
    (gt_mem_nhds (show L*(0:ℝ)^2 < δ by simpa using hδ))
  refine ⟨α,L,hα,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,(h₁.and (h₂.and (h₃.and h₄))).filter_mono nhdsWithin_le_nhds]
    with t hne ht
  have h := scale_pos (show t ≠ r from hne)
  rw [← scale_pow r t]
  refine ⟨h,le_of_lt ht.1,?_,?_,ht.2.2.2,?_,?_⟩
  · rw [pow_succ,← mul_assoc k α]
    exact mul_le_mul_of_nonneg_right (le_of_lt ht.2.1) h.le
  · rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (le_of_lt ht.2.2.1) (sq_nonneg _)
  · unfold L
    apply le_of_eq
    field_simp
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc.le (pow_pos h 3).le)
    ring

theorem shrinking_skew (x : X) (p : Patch F T M v w b k R) (H : SmoothFamily F) (hp : Periodic F spatial)
    (hr : |r-b| < k) (q : Fixed J τ) (m : Orbit τ (observed F T M v w r r) (J ξ))
    (hσ : 0 ≤ σ) (hs : 2*R*(1+R)*σ < c) :
    ∃ α L : ℝ, 0 < α ∧ 0 < L ∧ ∀ᶠ t : ℝ in 𝓝[≠] r,
      ∀ y, c*‖ξ‖^2 * |t-r| < skew (compress J (observed F T M v w r r x) ξ)
        (compress J (observed F T M v w r t y) ξ) →
      Witness F T M v w r t (J ξ) y α L σ := by
  obtain ⟨δ,hδ,hroom⟩ := LocalAction.Torus.margin H hp (p.fits _ hr).1
  obtain ⟨α,L,hα,hL,hnear⟩ := scales hδ p.speed r R hs
  have hK : ∀ᶠ t in 𝓝 r, |t-b| < k :=
    (show Continuous (fun t : ℝ => |t-b|) by fun_prop).continuousAt.eventually (gt_mem_nhds hr)
  refine ⟨α,L,hα,hL,?_⟩
  filter_upwards [hnear,hK.filter_mono nhdsWithin_le_nhds] with t ht hk y hsk'
  obtain ⟨hu,ha,h₁,h₂,h₃,h₄,h₅⟩ := ht
  obtain ⟨z,hz,h⟩ := outside (x:=x) (y:=y) p hr hk q m (mul_pos hα hu) ha h₁ hσ h₅ hsk'
  refine ⟨z,hz,h₂,joint hδ hroom (mul_pos hα hu) hz (by positivity) h₃.le h₄,?_⟩
  rw [J.norm_map]
  exact h

theorem shrinking (p : Patch F T M v w b k R) (H : SmoothFamily F) (hp : Periodic F spatial)
    (hr : |r-b| < k) (q : Fixed J τ) (m : Orbit τ (observed F T M v w r r) (J ξ))
    (hx : compress J (observed F T M v w r r x) ξ = G r ξ)
    (hsk : LocalForm.sensitive G (c*‖ξ‖^2) ξ r)
    (hσ : 0 ≤ σ) (hs : 2*R*(1+R)*σ < c) :
    ∃ α L : ℝ, 0 < α ∧ 0 < L ∧ ∀ᶠ t : ℝ in 𝓝[≠] r,
      ∀ y, compress J (observed F T M v w r t y) ξ = G t ξ →
      Witness F T M v w r t (J ξ) y α L σ := by
  obtain ⟨α,L,hα,hL,hu⟩ := shrinking_skew x p H hp hr q m hσ hs
  refine ⟨α,L,hα,hL,?_⟩
  filter_upwards [hu,hsk] with t ht hsk' y hy
  apply ht y
  rw [hx,hy]
  exact hsk'

#print axioms shrinking_skew
#print axioms shrinking
end ADM.Slice.Holonomy.State
