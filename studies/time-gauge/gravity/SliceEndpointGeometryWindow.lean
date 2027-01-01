import SliceEndpointGeometryBase

/-! # A uniform two-sided slant window for the whole compact family -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet} {l : Cov}
variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
  (hr : ∀ ξ, 0 < timeForm (F ξ₀) z ((F ξ).n z)) (hl : l ≠ 0)

variable [CompactSpace Ω]

include H hz hr in
theorem geometry_window (l : Cov) :
    ∀ᶠ t in 𝓝 (0:ℝ), slant z ((F ξ₀).n z) l t ∈ Multi.common F ∧
      ∀ ξ, 0 < speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) l t := by
  let Z := slant z ((F ξ₀).n z) l
  let α := timeForm (F ξ₀) z
  let μ := l.comp (pull (F ξ₀) z)
  have hc : Continuous Z := slant_continuous _ _ _
  have h0 : Z 0 ∈ Multi.common F := by simpa [Z] using hz
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), ∀ ξ ∈ (univ : Set Ω),
      0 < (α - t • μ) ((F ξ).n (Z t)) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro ξ _
    have hk : ContinuousAt (fun p : Ω × Jet => (F p.1).n p.2) (ξ,Z 0) :=
      H.normal.continuousAt ((isOpen_univ.prod H.open_common).mem_nhds ⟨mem_univ _,h0⟩)
    have hm : Continuous (fun p : ℝ × Ω => (p.2,Z p.1)) :=
      continuous_snd.prodMk (hc.comp continuous_fst)
    have hn : ContinuousAt (fun p : ℝ × Ω => (F p.2).n (Z p.1)) (0,ξ) :=
      hk.comp (x:=(0,ξ)) (f:=fun p : ℝ × Ω => (p.2,Z p.1)) hm.continuousAt
    have hd : ContinuousAt (fun p : ℝ × Ω => (α - p.1 • μ) ((F p.2).n (Z p.1))) (0,ξ) :=
      (continuousAt_const.sub (continuousAt_fst.smul continuousAt_const)).clm_apply hn
    exact hd.eventually (lt_mem_nhds (by simpa [Z,α] using hr ξ))
  filter_upwards [hc.continuousAt.eventually (H.open_common.eventually_mem h0),hf] with t ht hs
  exact ⟨ht,fun ξ => hs ξ (mem_univ _)⟩

/-- A scalar consequence of the inverse Gram determinant identities.
The third row is the actual raised spatial reading, with the factor four
absorbed by the half-gap convention. -/
theorem slant_values {f : Frame} {e : V} {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ}
    {t : ℝ} (ha : Adapted z e π α) (hf : z ∈ f.dom)
    (ht : slant z e l t ∈ f.dom) (h₁ : 0 < α (f.n z))
    (h₂ : 0 < speedAt f z e π α l t) :
    let r := α (f.n z)
    let u := l (π (f.n z))
    let m := l (f.up z l)
    let a := upper r u m
    let b := lower r u m
    r * Real.sqrt (q a b t) = speedAt f z e π α l t ∧
    r^2 * (halfSq a b / q a b t) = l (f.up (slant z e l t) l) := by
  intro r u m a b
  obtain ⟨hX,hW⟩ := characteristic_rescale (directional_nonneg hf l)
    (mul_pos h₂ h₁) (slant_square ha hf ht) (slant_raise ha hf ht)
  have hQ : q a b t = quad a b t := by rw [q,quad,mul_comm a t,mul_comm b t]
  rw [hQ]
  refine ⟨hX,?_⟩
  change r^2 * (a-b)^2 / quad a b t = 4 * l (f.up (slant z e l t) l) at hW
  unfold halfSq
  linear_combination hW / 4

#print axioms geometry_window
#print axioms slant_values
end ADM.Slice.Endpoint
