import SliceLaunchEntry

/-! # Actual choices of all five shear directions at one momentum -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Pair Sample Multi
open Sample.Binary (coord site ratio cross response)
open LaunchJensen (average reciprocal)
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {r : ι → ℝ}
  {h m : ℝ} {z : Jet} {k : Fin 3} {l : V →L[ℝ] ℝ}
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Quantum.TorusAtlas.Clip (Window)
variable {s c a t : ℝ} {u : Atlas s c}
open Quantum.TorusAtlas.Homogeneous (datum datum_pure datum_zero datum_eq local_trajectory positive_kick)
variable {δ : ℝ}

/-- Every sufficiently small positive α starts a vacuum clock in *each*
of the five shear slots, with the very same signed momentum. -/
theorem every_slot (w : Window u a) (j : Fin 5) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ T ε γ, Launch u a j (α * (-4/c)) T ε γ := by
  have ht : Tendsto (fun α : ℝ => α * (-4/c)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hd : Tendsto (datum s j) (𝓝 0) (𝓝 (s,0,0)) := by
    simpa only [datum_zero] using (show Continuous (datum s j) by unfold datum; fun_prop).tendsto 0
  have hb : Continuous (fun p => ‖(datum s j p).2‖) := by unfold datum; fun_prop
  have hn := (hb.continuousAt (x:=0)).eventually
    (gt_mem_nhds (show ‖(datum s j 0).2‖ < a/4 by
      simpa using (div_pos w.pos (by norm_num : (0:ℝ)<4))))
  filter_upwards [self_mem_nhdsWithin,(hd.comp ht).eventually u.near,
    ht.eventually hn,positive_kick u j] with α hα ha hδ hv
  obtain ⟨_,γ,hγ⟩ := local_trajectory u ha (datum_pure _ _ _)
  obtain ⟨ε,hc⟩ := hγ.clock hv
  obtain ⟨T,hT,hq⟩ := Motion.positive_segment hc.toTrajectory (by rw [datum_eq]) hδ
  exact ⟨T,ε,γ,mul_ne_zero (show 0 < α from hα).ne'
    (div_ne_zero (by norm_num) u.branch),hT,hc,hq⟩

theorem slots (w : Window u a) (hδ : 0 < δ) :
    ∃ (p : ℝ) (q : Fin 5 → Entry u a), 0 < |p| ∧ |p| < δ ∧
      ∀ j, (q j).j = j ∧ (q j).p = p := by
  have ht : Tendsto (fun α : ℝ => α * (-4/c)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hs := ht.abs.eventually (gt_mem_nhds (by simpa using hδ : |(0:ℝ)| < δ))
  obtain ⟨α,hm,hq⟩ := (hs.and (eventually_all.mpr (every_slot w))).exists
  choose T ε γ hl using hq
  exact ⟨α*(-4/c),fun j => ⟨j,_,T j,ε j,γ j,hl j⟩,abs_pos.mpr (hl 0).nonzero,
    hm,fun _ => ⟨rfl,rfl⟩⟩
#print axioms every_slot
#print axioms slots

end Ensemble

end ADM.Slice
