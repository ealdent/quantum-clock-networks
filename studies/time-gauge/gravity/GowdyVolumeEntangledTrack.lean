import GowdyVolumeEntangledBranch

/-! # Orthogonal clock records force asymptotic physical orthogonality

Both inputs undergo the same unitary evolution. Orthogonality of the
approximating envelopes therefore controls the inner product of the
initial physical vectors, without an independent orthogonality assumption.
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

private theorem inner_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y u z : H} (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (h : ⟪u,z⟫_ℂ = 0) :
    ‖⟪x,y⟫_ℂ‖ ≤ ‖x-u‖ + ‖y-z‖ := by
  have he : ⟪x,y⟫_ℂ = ⟪x-u,y⟫_ℂ + ⟪u,y-z⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, h, sub_zero, sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simpa only [hy, hu, one_mul, mul_one] using
    add_le_add (norm_inner_le_norm (𝕜 := ℂ) (x-u) y) (norm_inner_le_norm (𝕜 := ℂ) u (y-z))

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v w : ∀ n, E n} {s t d e : ℕ → ℝ} {f : Weyl.H}

theorem tracking (h : Tracks A v s t d) (hv : ∀ n, ‖v n‖ = 1) (p : Weyl.H) :
    Tendsto (fun n => ‖evolved (A n) (v n) (s n) (t n) p -
      tensor (envelope (s n) (t n) (d n) p) (U (A n) (s n) 0 (t n) (v n))‖)
      atTop (𝓝 0) := by
  simpa only [restored] using h.evolved hv p

variable (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
  (hd : Tracks A v s t d) (he : Tracks A w s t e)
include hv hw hd he

theorem automatic_orthogonality (hf : ‖f‖ = 1)
    (hfg : ∀ n, ⟪W 0 (d n) f, W 0 (e n) f⟫_ℂ = 0) :
    Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0) := by
  have ht := (tracking hd hv f).add (tracking he hw f)
  rw [add_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [← evolved_inner (A n) (v n) (w n) (s n) (t n) hf]
  exact inner_error (by rw [evolved_norm, hf, hw, one_mul])
    (by rw [tensor_norm, envelope_norm, hf, LinearIsometryEquiv.norm_map, hv, one_mul])
    (by rw [tensor_inner, envelope_orthogonal (hfg n), zero_mul])

theorem superposition_error (α β : ℂ) (p : Weyl.H) :
    Tendsto (fun n => ‖(α • evolved (A n) (v n) (s n) (t n) p +
      β • evolved (A n) (w n) (s n) (t n) p) -
      (α • tensor (envelope (s n) (t n) (d n) p) (U (A n) (s n) 0 (t n) (v n)) +
      β • tensor (envelope (s n) (t n) (e n) p) (U (A n) (s n) 0 (t n) (w n)))‖)
      atTop (𝓝 0) := by
  have ht := ((tracking hd hv p).const_mul ‖α‖).add ((tracking he hw p).const_mul ‖β‖)
  rw [mul_zero, mul_zero, add_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul]

theorem separation_limit (hf : ‖f‖ = 1)
    (hfg : ∀ n, ⟪W 0 (d n) f, W 0 (e n) f⟫_ℂ = 0) (α β : ℂ) :
    Tendsto (fun n => separation (α • evolved (A n) (v n) (s n) (t n) f +
      β • evolved (A n) (w n) (s n) (t n) f)) atTop (𝓝 (min ‖α‖ ‖β‖)) := by
  refine transfer ?_ (superposition_error hv hw hd he α β f)
  refine pair_limit (fun n => (envelope_norm _ _ _ _).trans hf)
    (fun n => (envelope_norm _ _ _ _).trans hf)
    (fun n => envelope_orthogonal (hfg n) _ _)
    (fun n => (LinearIsometryEquiv.norm_map _ _).trans (hv n))
    (fun n => (LinearIsometryEquiv.norm_map _ _).trans (hw n)) ?_ α β
  simp only [LinearIsometryEquiv.inner_map_map]
  exact automatic_orthogonality hv hw hd he hf hfg

theorem evolved_limit (hf : ‖f‖ = 1)
    (hfg : ∀ n, ⟪W 0 (d n) f, W 0 (e n) f⟫_ℂ = 0) (α β : ℂ) :
    Tendsto (fun n => separation (evolved (A n) (α • v n + β • w n) (s n) (t n) f))
      atTop (𝓝 (min ‖α‖ ‖β‖)) := by
  simp only [evolved_linear]
  exact separation_limit hv hw hd he hf hfg α β

#print axioms tracking
#print axioms automatic_orthogonality
#print axioms superposition_error
#print axioms separation_limit
#print axioms evolved_limit

end ADM.Gowdy.VolumeEntangled
