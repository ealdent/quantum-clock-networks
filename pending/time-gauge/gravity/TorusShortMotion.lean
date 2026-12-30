import TorusShortFringe
import TorusBoundarySpeed

/-! # Control of the short-time state near launch from either direction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open AntiWick.Infinite (physical_norm)
variable {A : Family} {α : Labels} {L : ℝ} {x : ℝ → ↥neutral}

theorem local_bound (ha : Stable A s) (hc : Center A s α L) :
    ∃ M > 0, ∃ δ > 0, ∀ h > 0, ∀ r : ℝ, |r-s| < δ → ‖(A h).H r‖ ≤ M := by
  obtain ⟨f,hf,C,hb,hi,_,he⟩ := hc
  obtain ⟨δ,hd,hg⟩ := ha 1 zero_lt_one
  have hn := (abs_nonneg _).trans (hb 0 0)
  refine ⟨1+C,by positivity,δ,hd,?_⟩
  intro h hh r hr
  have hs : ‖(A h).H s‖ ≤ C := by rw [he _ hh]; exact physical_norm _ _ _ _
  exact (norm_le_norm_sub_add _ ((A h).H s)).trans (add_le_add (hg h hh r hr) hs)

abbrev zoom := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 (0:ℝ))

theorem time_zero : Tendsto (fun z : ℝ × ℝ => z.1*z.2) zoom (𝓝 0) := by
  have h : Tendsto (fun z : ℝ × ℝ => z.1) zoom (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa only [mul_zero] using h.mul (tendsto_snd (g:=𝓝 (0:ℝ)))

theorem motion (ha : Stable A s) (hc : Center A s α L) (hu : ∀ h > 0, ‖x h‖ = 1)
    (κ : ℝ) :
    Tendsto (fun z : ℝ × ℝ => ‖propagator A κ s z.1 z.2 (x z.1) - x z.1‖) zoom (𝓝 0) := by
  obtain ⟨M,hM,δ,hd,hg⟩ := local_bound ha hc
  have hlim : Tendsto (fun z : ℝ × ℝ => |κ| * M * |z.2|) zoom (𝓝 0) := by
    simpa using (tendsto_snd (f:=𝓝[>] (0:ℝ)) (g:=𝓝 (0:ℝ))).abs.const_mul (|κ| * M)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hh : ∀ᶠ z : ℝ × ℝ in zoom, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  have ht : ∀ᶠ z : ℝ × ℝ in zoom, |z.1 * z.2| < δ :=
    time_zero.abs.eventually (gt_mem_nhds (by simpa))
  filter_upwards [hh,ht] with z hz ht'
  let h := z.1
  let v := z.2
  have hr : s+h*v ∈ Ioo (s-δ) (s+δ) := by
    change |h*v| < δ at ht'
    rw [abs_lt] at ht'
    constructor <;> linarith
  have hs : s ∈ Ioo (s-δ) (s+δ) := ⟨sub_lt_self _ hd,lt_add_of_pos_right _ hd⟩
  have hm {t w : ℝ} (ha' : t ∈ Ioo (s-δ) (s+δ)) (hb' : w ∈ Ioo (s-δ) (s+δ))
      (r : ℝ) (hr' : r ∈ Icc t w) : ‖(A h).H r‖ ≤ M := by
    exact hg h hz r (abs_lt.mpr ⟨by linarith [ha'.1,hr'.1],by linarith [hb'.2,hr'.2]⟩)
  have he : |κ/h| * M * |h*v| = |κ| * M * |v| := by
    rw [abs_div,abs_mul,abs_of_pos (show 0 < h from hz)]
    have hn : h ≠ 0 := ne_of_gt hz
    field_simp
  change ‖(A h).U (κ/h) s (s+h*v) (x h) - x h‖ ≤ |κ| * M * |v|
  rw [← he]
  rcases le_total s (s+h*v) with hle|hle
  · have hd' := Boundary.motion_bound (A h) (κ/h) s hle (hm hs hr) (hu _ hz)
    rw [Path.U_self,ContinuousLinearMap.one_apply,add_sub_cancel_left,norm_sub_rev] at hd'
    rwa [abs_of_nonneg (by linarith : 0 ≤ h*v)]
  · have hd' := Boundary.motion_bound (A h) (κ/h) s hle (hm hr hs) (hu _ hz)
    rw [Path.U_self,ContinuousLinearMap.one_apply,show s-(s+h*v) = -(h*v) by ring] at hd'
    rwa [abs_of_nonpos (by linarith : h*v ≤ 0)]

#print axioms local_bound
#print axioms time_zero
#print axioms motion

end ADM.Quantum.TorusAtlas.Clip.Short
