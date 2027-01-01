import SliceSignedGraphValues

/-! # Uniform two-direction tilts with independent frame orientations -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {F : Ω → Frame} {z : Jet} (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
    (i : (ℝ × ℝ) →L[ℝ] Cov) (hi : Function.Injective i)


/-- The normal signs are tracked individually, even on a disconnected family. -/
structure GraphRows (F : Ω → Frame) (z : Jet) (ξ₀ : Ω) (i : (ℝ × ℝ) →L[ℝ] Cov)
    (p : Plane Ω) (x : ℝ × ℝ) : Prop where
  patch : slant z ((F ξ₀).n z) (i x) 1 ∈ Multi.common F
  speed : ∀ ξ, p.d x ξ = speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1
  ne : ∀ ξ, p.d x ξ ≠ 0
  raised : ∀ v w ξ, p.H x v w ξ = i v ((F ξ).up (slant z ((F ξ₀).n z) (i x) 1) (i w))
  reading : p.d x =
    N F (timeForm (F ξ₀) z - (1:ℝ) • (i x).comp (pull (F ξ₀) z)) (slant z ((F ξ₀).n z) (i x) 1)

theorem slant_origin (z : Jet) (e : V) (i : (ℝ × ℝ) →L[ℝ] Cov) :
    slant z e (i 0) 1 = z := by
  refine Prod.ext rfl (ContinuousLinearMap.ext fun y => ?_)
  rw [slant_apply, map_zero, ContinuousLinearMap.zero_apply, mul_zero, zero_smul, add_zero]

theorem slant_tendsto (z : Jet) (e : V) (i : (ℝ × ℝ) →L[ℝ] Cov) :
    Tendsto (fun x => slant z e (i x) 1) (𝓝 0) (𝓝 z) := by
  have hd : Continuous (fun x => (i x).smulRight e) :=
    ((ContinuousLinearMap.smulRightL ℝ X V).flip e).continuous.comp i.continuous
  have hc : Continuous (fun x => slant z e (i x) 1) :=
    continuous_const.prodMk (continuous_const.add (continuous_const.smul hd))
  simpa only [slant_origin] using hc.tendsto 0

theorem graph_window :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), slant z ((F ξ₀).n z) (i x) 1 ∈ Multi.common F ∧
      ∀ ξ, 0 < speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1 * (graph H hz ξ₀ i hi).r ξ := by
  let Z := fun x => slant z ((F ξ₀).n z) (i x) 1
  let α := timeForm (F ξ₀) z
  let π := pull (F ξ₀) z
  let β := fun x => α - (1:ℝ) • (i x).comp π
  have hc : Tendsto Z (𝓝 0) (𝓝 z) := slant_tendsto _ _ _
  have h0 : Z 0 = z := slant_origin _ _ _
  have hc' : ContinuousAt Z 0 := by rw [ContinuousAt,h0]; exact hc
  have hb : Continuous β :=
    continuous_const.sub (continuous_const.smul (i.continuous.clm_comp continuous_const))
  have hf : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ ξ ∈ (univ : Set Ω),
      0 < β x ((F ξ).n (Z x)) * (graph H hz ξ₀ i hi).r ξ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro ξ _
    have hgood : Z 0 ∈ Multi.common F := h0.symm ▸ hz
    have hk : ContinuousAt (fun p : Ω × Jet => (F p.1).n p.2) (ξ,Z 0) :=
      H.normal.continuousAt ((isOpen_univ.prod H.open_common).mem_nhds ⟨mem_univ _,hgood⟩)
    have hm : ContinuousAt (fun p : (ℝ × ℝ) × Ω => (p.2,Z p.1)) (0,ξ) :=
      continuousAt_snd.prodMk_nhds (hc'.comp (f:=Prod.fst) (x:=(0,ξ)) continuousAt_fst)
    have hn : ContinuousAt (fun p : (ℝ × ℝ) × Ω => (F p.2).n (Z p.1)) (0,ξ) :=
      hk.comp (x:=(0,ξ)) (f:=fun p : (ℝ × ℝ) × Ω => (p.2,Z p.1)) hm
    have hd : ContinuousAt (fun p : (ℝ × ℝ) × Ω =>
        β p.1 ((F p.2).n (Z p.1)) * (graph H hz ξ₀ i hi).r p.2) (0,ξ) :=
      (((hb.comp continuous_fst).continuousAt).clm_apply hn).mul
        (((graph H hz ξ₀ i hi).r.continuous.comp continuous_snd).continuousAt)
    exact hd.eventually (lt_mem_nhds (by
      simpa [β,h0,α,graph_r,sq] using sq_pos_of_ne_zero ((graph H hz ξ₀ i hi).ne ξ)))
  filter_upwards [hc.eventually (H.open_common.eventually_mem hz),hf] with x ht hs
  exact ⟨ht,fun ξ => hs ξ (mem_univ _)⟩

theorem graph_rows :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), GraphRows F z ξ₀ i (graph H hz ξ₀ i hi) x := by
  filter_upwards [graph_window H hz ξ₀ i hi,(graph H hz ξ₀ i hi).Q_pos] with x ht hq
  have he (ξ : Ω) := graph_speed H hz ξ₀ i hi x ht.1 ξ (hq ξ) (ht.2 ξ)
  refine ⟨ht.1,he,fun ξ => (graph H hz ξ₀ i hi).d_ne x ξ (hq ξ),
    fun v w ξ => graph_raised H hz ξ₀ i hi x v w ht.1 ξ (hq ξ),?_⟩
  ext ξ
  rw [H.N_apply _ ht.1]
  exact he ξ

#print axioms slant_tendsto
#print axioms graph_window
#print axioms graph_rows
end ADM.Slice.Signed
