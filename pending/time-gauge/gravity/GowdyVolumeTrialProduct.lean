import GowdyVolumeTrialTent
import GowdyVolumeRotorLattice

/-! # Cyclic product of compact tents

A single factor can be replaced by a coordinate translation while the
other factors stay unchanged. This identity will transfer the scalar
difference bound directly to the product vector. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrial
open VolumeGraph VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {m N : ℕ} [NeZero N] {δ η : ℝ}

def profile (δ η : ℝ) (u : ZMod m × ZMod m) : ℝ :=
  tent δ u.1 * tent η u.2

theorem profile_nonneg (δ η : ℝ) (u : ZMod m × ZMod m) : 0 ≤ profile δ η u :=
  mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _)

def amplitude (δ η : ℝ) (c : Config N m) : ℝ := ∏ i, profile δ η (c i)

def rest (δ η : ℝ) (c : Config N m) (i : ZMod N) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, profile δ η (c j)

theorem amplitude_nonneg (δ η : ℝ) (c : Config N m) : 0 ≤ amplitude δ η c :=
  Finset.prod_nonneg (fun _ _ => profile_nonneg _ _ _)

theorem rest_nonneg (δ η : ℝ) (c : Config N m) (i : ZMod N) : 0 ≤ rest δ η c i :=
  Finset.prod_nonneg (fun _ _ => profile_nonneg _ _ _)

theorem amplitude_at (δ η : ℝ) (c : Config N m) (i : ZMod N) :
    amplitude δ η c = profile δ η (c i) * rest δ η c i :=
  (Finset.mul_prod_erase Finset.univ (fun j => profile δ η (c j)) (Finset.mem_univ i)).symm

theorem amplitude_add (δ η : ℝ) (c : Config N m) (i : ZMod N) (u : ZMod m × ZMod m) :
    amplitude δ η (c + kick i u) = profile δ η (c i + u) * rest δ η c i := by
  rw [amplitude_at δ η _ i,Pi.add_apply,kick_apply,if_pos rfl]
  apply congrArg (profile δ η (c i + u) * ·)
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Pi.add_apply,kick_apply,if_neg (Finset.mem_erase.mp hj).1,add_zero]

theorem amplitude_sub (δ η : ℝ) (c : Config N m) (i : ZMod N) (u : ZMod m × ZMod m) :
    amplitude δ η (c - kick i u) = profile δ η (c i - u) * rest δ η c i := by
  rw [amplitude_at δ η _ i,Pi.sub_apply,kick_apply,if_pos rfl]
  apply congrArg (profile δ η (c i - u) * ·)
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Pi.sub_apply,kick_apply,if_neg (Finset.mem_erase.mp hj).1,sub_zero]

def product (N m : ℕ) [NeZero N] (δ η : ℝ) : Space N m :=
  WithLp.toLp 2 fun c => (amplitude δ η c : ℂ)

theorem product_apply (δ η : ℝ) (c : Config N m) :
    product N m δ η c = (amplitude δ η c : ℂ) := rfl

theorem product_support {c : Config N m} (h : product N m δ η c ≠ 0) (i : ZMod N) :
    |readQ δ i c| < 2 ∧ |readPsi η i c| < 2 := by
  rw [product_apply,Complex.ofReal_ne_zero,amplitude_at δ η c i,profile] at h
  have hp := left_ne_zero_of_mul h
  exact ⟨radius_lt _ (left_ne_zero_of_mul hp),radius_lt _ (right_ne_zero_of_mul hp)⟩

theorem product_rotate (δ η : ℝ) (a : ZMod N) (c : Config N m) :
    product N m δ η (rotate a c) = product N m δ η c := by
  apply congrArg Complex.ofReal
  exact Equiv.prod_comp (Equiv.addRight a) (fun i => profile δ η (c i))

variable [NeZero m]

theorem product_ne (N m : ℕ) [NeZero N] [NeZero m] (δ η : ℝ) :
    product N m δ η ≠ 0 := by
  intro h
  have hz : product N m δ η 0 = 0 := congrArg (fun x : Space N m => x 0) h
  rw [product_apply,Complex.ofReal_eq_zero] at hz
  apply ne_of_gt _ hz
  apply Finset.prod_pos
  intro i _
  change 0 < tent δ (0 : ZMod m) * tent η (0 : ZMod m)
  rw [tent_zero,tent_zero]
  norm_num

theorem product_fixed (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    product N m δ η ∈ fixed (lattice N m δ η hbar) := by
  rw [mem_fixed]
  ext c
  exact product_rotate δ η 1 c

#print axioms profile
#print axioms profile_nonneg
#print axioms amplitude
#print axioms rest
#print axioms amplitude_nonneg
#print axioms rest_nonneg
#print axioms amplitude_at
#print axioms amplitude_add
#print axioms amplitude_sub
#print axioms product
#print axioms product_apply
#print axioms product_support
#print axioms product_rotate
#print axioms product_ne
#print axioms product_fixed

end ADM.Gowdy.VolumeTrial
