import GowdyVolumeEntangledBase

/-! # Separation for two branches with orthogonal envelopes

Distance is taken to the set of all product vectors. The upper and
lower bounds coincide for orthogonal physical vectors. A perturbation
of the wave function changes the distance by at most its norm.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v w : E} {f g : Weyl.H}

theorem pair_norm_sq (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f,g⟫_ℂ = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (α β : ℂ) :
    ‖α • tensor f v + β • tensor g w‖^2 = ‖α‖^2 + ‖β‖^2 :=
  orthogonal_sq (by rw [tensor_norm, hf, hv, mul_one])
    (by rw [tensor_norm, hg, hw, mul_one]) (by rw [tensor_inner, hfg, zero_mul]) α β

theorem pair_lower (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f,g⟫_ℂ = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (α β : ℂ) :
    Real.sqrt ((min ‖α‖ ‖β‖)^2 - (max ‖α‖ ‖β‖)^2 * ‖⟪v,w⟫_ℂ‖) ≤
      separation (α • tensor f v + β • tensor g w) := by
  apply le_separation
  intro Y hY
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), pair_norm_sq hf hg hfg hv hw]
  have he : (min ‖α‖ ‖β‖)^2 + (max ‖α‖ ‖β‖)^2 = ‖α‖^2 + ‖β‖^2 := by
    rcases le_total ‖α‖ ‖β‖ with h | h
    · rw [min_eq_left h, max_eq_right h]
    rw [min_eq_right h, max_eq_left h, add_comm]
  linarith only [he, product_overlap hf hg hfg hv hw α β hY]

theorem pair_upper (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (α β : ℂ) :
    separation (α • tensor f v + β • tensor g w) ≤ min ‖α‖ ‖β‖ := by
  have hp (c : ℂ) (p : Weyl.H) (x : E) : Product (c • tensor p x) :=
    (tensor_product p x).smul (z := fun _ => c) (Lp.coeFn_smul c _)
  apply le_min
  · refine (separation_le _ (hp β g w)).trans_eq ?_
    rw [add_sub_cancel_right, norm_smul, tensor_norm, hf, hv, mul_one, mul_one]
  refine (separation_le _ (hp α f v)).trans_eq ?_
  rw [add_sub_cancel_left, norm_smul, tensor_norm, hg, hw, mul_one, mul_one]

theorem pair_eq (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f,g⟫_ℂ = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫_ℂ = 0) (α β : ℂ) :
    separation (α • tensor f v + β • tensor g w) = min ‖α‖ ‖β‖ := by
  refine (pair_upper hf hg hv hw α β).antisymm ?_
  have he := pair_lower hf hg hfg hv hw α β
  rw [hvw, norm_zero, mul_zero, sub_zero, Real.sqrt_sq (by positivity)] at he
  exact he

theorem separation_dist (X Y : Kin E) :
    dist (separation X) (separation Y) ≤ ‖X - Y‖ := by
  simpa only [separation, NNReal.coe_one, one_mul, dist_eq_norm] using
    (Metric.lipschitz_infDist_pt {Z : Kin E | Product Z}).dist_le_mul X Y

section Family

variable {F : ℕ → Type} [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℂ (F n)]
  {u v : ∀ n, F n} {p q : ℕ → Weyl.H} {X Y : ∀ n, Kin (F n)}

theorem pair_limit (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hpq : ∀ n, ⟪p n,q n⟫_ℂ = 0)
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1)
    (huv : Tendsto (fun n => ⟪u n,v n⟫_ℂ) atTop (𝓝 0)) (α β : ℂ) :
    Tendsto (fun n => separation (α • tensor (p n) (u n) + β • tensor (q n) (v n)))
      atTop (𝓝 (min ‖α‖ ‖β‖)) := by
  have ht := (tendsto_const_nhds (x := (min ‖α‖ ‖β‖)^2) |>.sub
    (huv.norm.const_mul ((max ‖α‖ ‖β‖)^2))).sqrt
  rw [norm_zero, mul_zero, sub_zero, Real.sqrt_sq (by positivity)] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => pair_lower (hp n) (hq n) (hpq n) (hu n) (hv n) α β)
    (fun n => pair_upper (hp n) (hq n) (hu n) (hv n) α β)

theorem transfer {r : ℝ}
    (ht : Tendsto (fun n => separation (Y n)) atTop (𝓝 r))
    (he : Tendsto (fun n => ‖X n - Y n‖) atTop (𝓝 0)) :
    Tendsto (fun n => separation (X n)) atTop (𝓝 r) :=
  ht.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm]; exact separation_dist (X n) (Y n)) he)

end Family

#print axioms pair_norm_sq
#print axioms pair_lower
#print axioms pair_upper
#print axioms pair_eq
#print axioms separation_dist
#print axioms pair_limit
#print axioms transfer

end ADM.Gowdy.VolumeEntangled
