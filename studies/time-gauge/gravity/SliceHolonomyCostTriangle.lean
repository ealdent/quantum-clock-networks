import SliceHolonomyCostTime

/-! # Horizontal triangle obstruction, insensitive to scalar phases -/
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

/-- The triangle uses only the two horizontal surfaces and a fixed anchor. -/
def trianglePrice (F : Ω → Frame) (T : Transport E) (M : Surface → X → Readout Ω E)
    (O : Surface) (v w : X) (r t : ℝ) (y : X) : ℝ :=
  let Y := (M (horizontal t) y).avg (Events.component F t y v w)
  let J := T.loop O (horizontal t) (horizontal r)
  ‖Y * J - J * Y‖

theorem trianglePrice_self :
    trianglePrice F T M (horizontal r) v w r t y = 0 := by
  have he : T.loop (horizontal r) (horizontal t) (horizontal r) = 1 := by
    ext x
    rw [Transport.loop_apply,T.refl,T.undo]
    rfl
  simp [trianglePrice,he]

namespace Patch
variable (p : Patch F T M v w b k R)
include p

theorem price_phase (ht : |t-b| < k) (phase : ℂ) :
    price F T M O v w r t y B ≤
      2*R*‖T.around O (horizontal r) B (horizontal t) - phase • (1 : Op E)‖ := by
  let Y := (M (horizontal t) y).avg (Events.component F t y v w)
  have hY : ‖Y‖ ≤ R := ((M _ _).avg_norm _).trans (p.bound t ht y)
  refine (Transport.commutator_le_gap ((Commute.one_right Y).smul_right phase)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num)) (norm_nonneg _)

theorem price_triangle (ht : |t-b| < k) :
    price F T M O v w r t y B ≤ trianglePrice F T M O v w r t y +
      2*R*‖T.leg r B t - T.leg r (horizontal r) t‖ := by
  let Y := (M (horizontal t) y).avg (Events.component F t y v w)
  have hY : ‖Y‖ ≤ R := ((M _ _).avg_norm _).trans (p.bound t ht y)
  let J := T.around O (horizontal r) B (horizontal t)
  let L := T.loop O (horizontal t) (horizontal r)
  have he : Y * J - J * Y = Y * L - L * Y + (Y * (J-L) - (J-L) * Y) := by
    rw [mul_sub,sub_mul]
    abel
  rw [← T.norm_around_sub_loop O]
  change ‖Y * J - J * Y‖ ≤ ‖Y * L - L * Y‖ + 2*R*‖J-L‖
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hx := Transport.commutator_le_gap (Y:=J-L) (Commute.zero_right Y)
  rw [sub_zero] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num))
    (norm_nonneg _))

/-- Smoothness of the local time leg transfers the lower bound to the
horizontal triangle, even if O is remote. This conclusion needs no
regularity at the anchor and is independent of the selected witness. -/
theorem triangle (H : SmoothFamily F) (hp : Periodic F spatial)
    (g : Response G c D) (hr : |r-b| < k) (hr' : |r| < D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x)
    (hT : T.TimeRegular F r) (hσ : 0 ≤ σ) (hs : σ < c / (2*R)) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (meter F T M O v w t y) = G t y →
      σ * |t-r| ≤ trianglePrice F T M O v w r t y := by
  have hR := p.size
  obtain ⟨σ',h₁,h₂⟩ := exists_between hs
  obtain ⟨α,L,_,_,hu⟩ := p.shrinking H hp g hr hr' q m hx (hσ.trans h₁.le) h₂
  obtain ⟨δ,hδ,hsmall⟩ := hT.small (p.fits _ hr)
    (div_pos (sub_pos.mpr h₁) (show 0 < 2*R by positivity))
  have hnear : ∀ᶠ t in 𝓝 r, L*scale r t^2 < δ :=
    (((scale_limit r).pow 2).const_mul L).eventually (gt_mem_nhds (by simpa using hδ))
  have hK : ∀ᶠ t in 𝓝 r, |t-b| < k :=
    (show Continuous (fun t : ℝ => |t-b|) by fun_prop).continuousAt.eventually (gt_mem_nhds hr)
  filter_upwards [hu,(hnear.and hK).filter_mono nhdsWithin_le_nhds] with t h ht y hy
  obtain ⟨z,B,_,hd,hB,hc⟩ := h y hy
  have h₃ := hsmall B hB.1 (fun u => (hB.2.2.2 u).trans ht.1) _ (hd.trans_lt ht.1)
  have h₄ := (hc.at_joint hB).1.trans ((p.price_triangle ht.2).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*R by positivity))))
  rw [show 2*R*((σ'-σ)/(2*R)*|t-r|) = (σ'-σ)*|t-r| by field_simp] at h₄
  linarith only [h₄]

/-- For the reference anchor the horizontal triangle is the identity. -/
theorem isolated (H : SmoothFamily F) (hp : Periodic F spatial)
    (g : Response G c D) (hr : |r-b| < k) (hr' : |r| < D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M (horizontal r) v w r))
    (hx : compress J (meter F T M (horizontal r) v w r x) = G r x)
    (hT : T.TimeRegular F r) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (meter F T M (horizontal r) v w t y) ≠ G t y := by
  have hR := p.size
  obtain ⟨σ,hσ,hu⟩ := exists_between (div_pos g.pos (show 0 < 2*R by positivity))
  filter_upwards [self_mem_nhdsWithin,p.triangle H hp g hr hr' q m hx hT hσ.le hu] with
    t hne h y hy
  have hv := h y hy
  rw [trianglePrice_self] at hv
  exact (mul_pos hσ (abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from hne)))).not_ge hv

#print axioms price_phase
#print axioms price_triangle
#print axioms triangle
#print axioms isolated
end Patch
#print axioms trianglePrice_self
end ADM.Slice.Holonomy
