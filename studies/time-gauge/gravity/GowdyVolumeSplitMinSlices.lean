import GowdyVolumeJoinedPair

/-! # Slicing the two-ring Hilbert space

The inner product splits as a sum over slices on either ring. This
allows independent estimates on the two terms of a tensor sum even
when the original vector is entangled. -/
noncomputable section
namespace ADM.Gowdy.VolumeSplitMin
open VolumeRotor VolumeJoin VolumeProp
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

section Coordinates

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (σ : Z ≃ X × Y)

def slice (j : Y) : Wave Z →ₗ[ℂ] Wave X where
  toFun z := WithLp.toLp 2 fun i => z (σ.symm (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inner_slices (z w : Wave Z) :
    ⟪z,w⟫_ℂ = ∑ j, ⟪slice σ j z,slice σ j w⟫_ℂ := by
  simp only [PiLp.inner_apply]
  rw [← Equiv.sum_comp σ.symm (fun i => ⟪z i,w i⟫_ℂ), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem norm_slices (z : Wave Z) : ‖z‖^2 = ∑ j, ‖slice σ j z‖^2 := by
  have h := inner_slices σ z z
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

end Coordinates

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M))
local notation "L" => splitConfig (m := m) e
local notation "R" => Equiv.trans (splitConfig (m := m) e) (Equiv.prodComm _ _)

theorem slice_left (x : Space N m) (y : Space M m) (j : Config M m) :
    slice L j (tensor e x y) = y j • x := by
  ext i
  change x (L (Equiv.symm L (i,j))).1 * y (L (Equiv.symm L (i,j))).2 = y j * x i
  rw [Equiv.apply_symm_apply,mul_comm]

theorem slice_right (x : Space N m) (y : Space M m) (i : Config N m) :
    slice R i (tensor e x y) = x i • y := by
  ext j
  change x (L (Equiv.symm L (i,j))).1 * y (L (Equiv.symm L (i,j))).2 = x i * y j
  rw [Equiv.apply_symm_apply]

theorem expand (z : Space (N+M) m) :
    z = ∑ j, tensor e (slice L j z) (EuclideanSpace.single j 1) := by
  ext c
  change z c = EuclideanSpace.proj (𝕜 := ℂ) c (∑ j, tensor e (slice L j z) (EuclideanSpace.single j 1))
  rw [map_sum]
  change z c = ∑ j, slice L j z (L c).1 * EuclideanSpace.single j (1:ℂ) (L c).2
  rw [Finset.sum_eq_single (L c).2]
  · rw [EuclideanSpace.single_apply,if_pos rfl,mul_one]
    change z c = z (Equiv.symm L (L c))
    rw [Equiv.symm_apply_apply]
  · intro j _ hj
    rw [EuclideanSpace.single_apply,if_neg (Ne.symm hj),mul_zero]
  · simp

theorem inner_split {A : SiteOp (N+M) m} {B : SiteOp N m} {D : SiteOp M m}
    (ha : ∀ x y, A (tensor e x y) = tensor e (B x) y + tensor e x (D y))
    (z w : Space (N+M) m) :
    ⟪z,A w⟫_ℂ = (∑ j, ⟪slice L j z,B (slice L j w)⟫_ℂ) +
      ∑ i, ⟪slice R i z,D (slice R i w)⟫_ℂ := by
  have h (x : Space N m) (y : Space M m) :
      ⟪z,A (tensor e x y)⟫_ℂ =
        (∑ j, ⟪slice L j z,B (slice L j (tensor e x y))⟫_ℂ) +
        ∑ i, ⟪slice R i z,D (slice R i (tensor e x y))⟫_ℂ := by
    rw [ha,inner_add_right,inner_slices L z (tensor e (B x) y),
      inner_slices R z (tensor e x (D y))]
    simp only [slice_left,slice_right,map_smul]
  rw [expand e w]
  simp only [map_sum,inner_sum,h,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

#print axioms slice
#print axioms inner_slices
#print axioms norm_slices
#print axioms slice_left
#print axioms slice_right
#print axioms expand
#print axioms inner_split
end ADM.Gowdy.VolumeSplitMin
