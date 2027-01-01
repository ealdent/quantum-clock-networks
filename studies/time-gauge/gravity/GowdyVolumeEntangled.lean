import GowdyVolumeEntangledNormalize

/-! # Entanglement of two differently displaced clock branches

One fixed unit envelope suffices for every grid. The distance from the
evolved superposition to all product vectors tends to the smaller
absolute weight. The normalized version divides this limit by the
Euclidean norm of the two weights. The volume-coordinate reading
has the same distance.
-/

noncomputable section
namespace ADM.Gowdy.VolumeEntangled
open Filter Set MeasureTheory History VolumeProp VolumeChannel
open ArealFourier (tensor tensor_norm tensor_inner fourier)
open VolumeRotor (separation separation_le le_separation Product tensor_product)
open Weyl (phase W)
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {t d e : ℝ}
  (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
  (hd : Tracks A v s (fun _ => t) (fun _ => d))
  (he : Tracks A w s (fun _ => t) (fun _ => e)) (hne : d ≠ e)

include hv hw hd he hne

theorem orthogonality : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0) :=
  automatic_orthogonality hv hw hd he (packet_unit hne) (fun _ => packet_orthogonal hne)

theorem superposition_limit (α β : ℂ) :
    Tendsto (fun n => separation (α • evolved (A n) (v n) (s n) t (packet d e) +
      β • evolved (A n) (w n) (s n) t (packet d e))) atTop (𝓝 (min ‖α‖ ‖β‖)) :=
  separation_limit hv hw hd he (packet_unit hne) (fun _ => packet_orthogonal hne) α β

theorem entangled {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ separation (α • evolved (A n) (v n) (s n) t f +
        β • evolved (A n) (w n) (s n) t f) := by
  have hp : 0 < min ‖α‖ ‖β‖ := lt_min (norm_pos_iff.mpr hα) (norm_pos_iff.mpr hβ)
  exact ⟨packet d e, packet_unit hne, _, half_pos hp,
    (superposition_limit hv hw hd he hne α β).eventually_const_le (half_lt_self hp)⟩

theorem normalized {α β : ℂ} (hα : α ≠ 0) :
    (∀ᶠ n in atTop, ‖unitPart (α • v n + β • w n)‖ = 1) ∧
    Tendsto (fun n => separation
      (evolved (A n) (unitPart (α • v n + β • w n)) (s n) t (packet d e)))
      atTop (𝓝 (min ‖α‖ ‖β‖ / Real.sqrt (‖α‖^2 + ‖β‖^2))) :=
  normalized_limit hv hw hd he (packet_unit hne) (fun _ => packet_orthogonal hne) hα

theorem volume_limit {α β : ℂ} (hα : α ≠ 0) :
    Tendsto (fun n => separation (VolumeFlow.slice (A n) t (shift (s n)
      (tensor (packet d e) (unitPart (α • v n + β • w n))))))
      atTop (𝓝 (min ‖α‖ ‖β‖ / Real.sqrt (‖α‖^2 + ‖β‖^2))) := by
  simp only [slice_separation]
  exact (normalized hv hw hd he hne (β := β) hα).2

/-- A normalized product input produces a normalized output uniformly
separated from every product in the volume-coordinate representation. -/
theorem volume_entangled {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      let X := shift (s n) (tensor (packet d e) (unitPart (α • v n + β • w n)))
      Product X ∧ ‖X‖ = 1 ∧ ‖VolumeFlow.slice (A n) t X‖ = 1 ∧
        c ≤ separation (VolumeFlow.slice (A n) t X) := by
  have hp : 0 < min ‖α‖ ‖β‖ / Real.sqrt (‖α‖^2 + ‖β‖^2) :=
    div_pos (lt_min (norm_pos_iff.mpr hα) (norm_pos_iff.mpr hβ)) (by positivity)
  refine ⟨_, half_pos hp, ?_⟩
  filter_upwards [(normalized hv hw hd he hne (β := β) hα).1,
    (volume_limit hv hw hd he hne (β := β) hα).eventually_const_le (half_lt_self hp)]
    with n hu hl
  dsimp only
  refine ⟨?_, ?_, ?_, hl⟩
  · rw [← ArealFree.W_shift, ArealFourier.W_tensor]
    exact tensor_product _ _
  · rw [LinearIsometryEquiv.norm_map, tensor_norm, packet_unit hne, hu, one_mul]
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, tensor_norm,
    packet_unit hne, hu, one_mul]

#print axioms orthogonality
#print axioms superposition_limit
#print axioms entangled
#print axioms normalized
#print axioms volume_limit
#print axioms volume_entangled

end ADM.Gowdy.VolumeEntangled
