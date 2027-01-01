import GowdyVolumeJoinedBase

/-! # Sums, expectations and product evolution on two rings -/

noncomputable section
namespace ADM.Gowdy.VolumeJoined
open VolumeRotor VolumeTrial VolumeSeam VolumeJoin VolumeProp
open VolumeGraph (P C model)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M))

theorem tensor_sum (A : ZMod (N+M) → SiteOp (N+M) m)
    (B : ZMod N → SiteOp N m) (D : ZMod M → SiteOp M m)
    (x : Space N m) (y : Space M m)
    (hl : ∀ i, A (e (.inl i)) (tensor e x y) = tensor e (B i x) y)
    (hr : ∀ i, A (e (.inr i)) (tensor e x y) = tensor e x (D i y)) :
    (∑ i, A i) (tensor e x y) =
      tensor e ((∑ i, B i) x) y + tensor e x ((∑ i, D i) y) := by
  rw [← Equiv.sum_comp e A,Fintype.sum_sum_type,ContinuousLinearMap.add_apply]
  simp only [ContinuousLinearMap.sum_apply,hl,hr,map_sum]

theorem tensor_expectation {x : Space N m} {y : Space M m}
    {A : SiteOp (N+M) m} {B : SiteOp N m} {D : SiteOp M m}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : A (tensor e x y) = tensor e (B x) y + tensor e x (D y)) :
    (⟪tensor e x y,A (tensor e x y)⟫_ℂ).re =
      (⟪x,B x⟫_ℂ).re + (⟪y,D y⟫_ℂ).re := by
  rw [he,inner_add_right,tensor_inner,tensor_inner,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,hx,hy]
  simp

theorem tensor_derivative {x : ℝ → Space N m} {y : ℝ → Space M m}
    {u : Space N m} {v : Space M m} {t : ℝ}
    (hx : HasDerivAt x ((-Complex.I) • u) t)
    (hy : HasDerivAt y ((-Complex.I) • v) t) :
    HasDerivAt (fun r => tensor e (x r) (y r))
      ((-Complex.I) • (tensor e u (y t) + tensor e (x t) v)) t := by
  have hd : HasDerivAt (fun r => tensor e (x r) (y r))
      (tensor e (x t) ((-Complex.I) • v) + tensor e ((-Complex.I) • u) (y t)) t :=
    ContinuousLinearMap.hasDerivAt_of_bilinear
      (B := (tensor (m := m) e).bilinearRestrictScalars ℝ) hx hy
  rwa [map_smul,map_smul,ContinuousLinearMap.smul_apply,← smul_add,
    add_comm (tensor e (x t) v)] at hd

#print axioms tensor_sum
#print axioms tensor_expectation
#print axioms tensor_derivative

end ADM.Gowdy.VolumeJoined
