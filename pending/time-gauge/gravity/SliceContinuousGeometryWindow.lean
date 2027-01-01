import SliceContinuousGeometrySpeed

/-! # One tilt uniform over a compact parameter space -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω]
variable {F : Ω → Frame} {z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ} {t : ℝ} {f : Frame}
open Set
variable [CompactSpace Ω]

/-- Joint openness is a sufficient condition for a uniform patch.
Openness of each frame separately is not used as a substitute. -/
theorem common_patch_open
    (ho : IsOpen {p : Ω × Jet | p.2 ∈ (F p.1).dom}) : IsOpen (Multi.common F) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have he : univ ×ˢ ({y} : Set Jet) ⊆ {p : Ω × Jet | p.2 ∈ (F p.1).dom} := by
    rintro ⟨ω,w⟩ ⟨_,hw⟩
    obtain rfl : w = y := hw
    exact hy ω
  obtain ⟨A,B,_,hB,hA,hyB,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho he
  exact mem_of_superset (hB.mem_nhds (hyB (mem_singleton y))) fun _ hw ω =>
    h (show (ω,_) ∈ A ×ˢ B from ⟨hA (mem_univ ω),hw⟩)

/-- A common tilt window in the chosen direction suffices. Every
sufficiently small positive t works, with a fixed lower bound 1/2. -/
theorem tilts_of_window (F : Ω → Frame) (hz : z ∈ Multi.common F)
    (he : ∀ ω, (F ω).n z = e) (l : Cov)
    (hw : ∀ᶠ s in 𝓝 (0 : ℝ), slant z e l s ∈ Multi.common F)
    (hc : Continuous (fun ω => l ((F ω).up z l))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r : Tilt Ω, r.Realizes F z e l ∧ r.t = t ∧ r.a = 1/2 := by
  let m : C(Ω,ℝ) := ⟨_,hc⟩
  obtain ⟨D,hD⟩ := isCompact_univ.bddAbove_image m.continuous.continuousOn
  have hsize : ∀ᶠ t in 𝓝 (0:ℝ), t^2 * D < 3/4 :=
    (show Continuous (fun t : ℝ => t^2 * D) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨δ,hδ,hsl⟩ := Metric.mem_nhds_iff.mp hw
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hsize,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht htD htδ
  change 0 < t at ht
  have hseg : ∀ s ∈ Icc 0 t, slant z e l s ∈ Multi.common F := by
    intro s hs
    apply hsl
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt htδ
  let d : C(Ω,ℝ) := ⟨fun ω => Real.sqrt (1 - t^2 * m ω), by fun_prop⟩
  have hb (ω : Ω) : t^2 * m ω < 3/4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD ⟨ω,mem_univ _,rfl⟩) (sq_nonneg t)) htD
  have hd (ω : Ω) : (d ω)^2 = 1 - t^2 * m ω :=
    Real.sq_sqrt (by linarith only [hb ω])
  have hr (ω : Ω) : d ω ∈ Icc (1/2:ℝ) 1 := by
    have hp : 0 ≤ m ω := directional_nonneg (hz ω) l
    have hn : 0 ≤ d ω := Real.sqrt_nonneg _
    constructor
    · nlinarith only [hn,hd ω,hb ω]
    · nlinarith only [hd ω,mul_nonneg (sq_nonneg t) hp]
  have d₀ (ω : Ω) : d ω ≠ 0 := ((show (0:ℝ) < 1/2 by norm_num).trans_le (hr ω).1).ne'
  let g : C(Ω,ℝ) := ⟨fun ω => ((d ω)^2 - 1) / (d ω)^3,
    ((d.continuous.pow 2).sub continuous_const).div (d.continuous.pow 3)
      (fun ω => pow_ne_zero _ (d₀ ω))⟩
  let r : Tilt Ω := ⟨m,t,ht.ne',d,g,1/2,by norm_num,hr,hd,fun _ => rfl⟩
  exact ⟨r,⟨hz,he,fun _ => rfl,ht,hseg⟩,rfl,rfl⟩

theorem tilts (F : Ω → Frame) (hz : z ∈ Multi.common F)
    (he : ∀ ω, (F ω).n z = e) (ho : IsOpen {p : Ω × Jet | p.2 ∈ (F p.1).dom})
    (l : Cov) (hc : Continuous (fun ω => l ((F ω).up z l))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r : Tilt Ω, r.Realizes F z e l ∧ r.t = t ∧ r.a = 1/2 := by
  refine tilts_of_window F hz he l ?_ hc
  have h₀ : slant z e l 0 ∈ Multi.common F := by rwa [slant_zero]
  exact (slant_continuous z e l).continuousAt.eventually ((common_patch_open ho).eventually_mem h₀)

theorem exists_tilt (F : Ω → Frame) (hz : z ∈ Multi.common F)
    (he : ∀ ω, (F ω).n z = e) (ho : IsOpen {p : Ω × Jet | p.2 ∈ (F p.1).dom})
    (l : Cov) (hc : Continuous (fun ω => l ((F ω).up z l))) :
    ∃ r : Tilt Ω, r.Realizes F z e l := by
  obtain ⟨_,r,hr,_⟩ := (tilts F hz he ho l hc).exists
  exact ⟨r,hr⟩

#print axioms common_patch_open
#print axioms tilts_of_window
#print axioms exists_tilt
end ADM.Slice.ContinuousMeter
