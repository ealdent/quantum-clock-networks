import GowdyVolumeProfile
import GowdyVolumePhaseContrast

/-! # Phase tracking and extraction at a fixed log area -/
noncomputable section
namespace ADM.Gowdy.VolumeRobust
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumePhase VolumeStrong VolumeChannel
open VolumeFlow VolumeSequence VolumeSubtract
open VolumeCrossing (crossing)
open scoped InnerProductSpace ENNReal
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A B : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {c t : ℝ}

theorem track (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (he : Concentrates A v s) {d : ℝ}
    (hd : Tendsto (fun n => action (A n) (v n) (s n) t) atTop (𝓝 d)) :
    Tracks A v s (fun _ => t) (fun _ => d) := by
  intro p
  obtain ⟨ε,hε,hz⟩ := he |t|
  have hD : Tendsto (fun n => |action (A n) (v n) (s n) t - d|) atTop (𝓝 0) := by
    simpa using (hd.sub_const d).abs
  have hc := (hε.const_mul (2*|p| * |t|)).add ((hD.const_mul (2*|p|)).add
    ((tendsto_const_nhds (x := 2*|p|^2)).div_atTop hs |>.mul_const |d|))
  simp only [mul_zero,zero_mul,zero_add] at hc
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [hz,hs.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_ge_atTop (-2*p))] with n hn hn' hp
  refine VolumeStrong.bound (A n) (v n) hn' (by linarith) (hv n) le_rfl hn.1 ?_ le_rfl le_rfl
  intro r hr
  exact hn.2 r (abs_le.mpr
    ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le t)).trans hr.1,
      hr.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩)

theorem along (he : Concentrates A v s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    @Concentrates (fun n => E (φ n)) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun n => A (φ n)) (fun n => v (φ n)) (s ∘ φ) := by
  intro h
  obtain ⟨ε,ht,hu⟩ := he h
  exact ⟨ε ∘ φ,ht.comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually hu⟩

theorem compact {f g : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |f n| ≤ C ∧ |g n| ≤ C) :
    ∃ (φ : ℕ → ℕ) (a b : ℝ), StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 a) ∧ Tendsto (g ∘ φ) atTop (𝓝 b) := by
  obtain ⟨u,_,φ,hφ,hu⟩ := ((isCompact_Icc (a := -C) (b := C)).prod
    (isCompact_Icc (a := -C) (b := C))).tendsto_subseq
    (x := fun n => (f n,g n)) (fun n => ⟨abs_le.mp (hb n).1,abs_le.mp (hb n).2⟩)
  exact ⟨φ,u.1,u.2,hφ,(continuous_fst.tendsto u).comp hu,(continuous_snd.tendsto u).comp hu⟩

#print axioms track
#print axioms along
#print axioms compact

end ADM.Gowdy.VolumeRobust
