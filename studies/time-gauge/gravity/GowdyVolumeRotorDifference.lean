import GowdyVolumeRotorBessel

/-! # Orthogonality from independent additive shifts of configurations -/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

variable {ι κ : Type} [AddCommGroup ι] [Fintype ι] [Fintype κ]

def difference (u : ι) (x : Wave ι) := pull (Equiv.addRight u) x - x

theorem difference_apply (u : ι) (x : Wave ι) (c : ι) : difference u x c = x (c+u) - x c := rfl

theorem difference_flip (u : ι) (x y : Wave ι) :
    ⟪difference u x,y⟫_ℂ = ⟪x,difference (-u) y⟫_ℂ := by
  have h : (pull (Equiv.addRight u)).symm y = pull (Equiv.addRight (-u)) y := by
    ext c
    rw [pull_symm_apply,pull_apply,Equiv.addRight_symm]
  rw [difference,difference,inner_sub_left,inner_sub_right,
    LinearIsometryEquiv.inner_map_eq_flip,h]

theorem difference_bound (u : ι) (x : Wave ι) : ‖difference u x‖ ≤ 2 * ‖x‖ := by
  exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,two_mul])

theorem difference_swap (u v : ι) (x : Wave ι) :
    difference u (difference v x) = difference v (difference u x) := by
  ext c
  simp only [difference_apply]
  rw [add_right_comm c u v]
  abel

theorem difference_zero (u : ι) : difference u 0 = 0 := by rw [difference,map_zero,sub_zero]

def mixed (u v : ι) (x : Wave ι) := difference u (difference v x)

theorem mixed_apply (u v : ι) (x : Wave ι) (c : ι) :
    mixed u v x c = (x (c+u+v) - x (c+u)) - (x (c+v) - x c) := rfl

theorem mixed_norm (u v : ι) (x : Wave ι) : ‖mixed u v x‖ ≤ 4 * ‖x‖ := by
  refine (difference_bound u _).trans ?_
  linarith [difference_bound v x]

theorem mixed_flip (u v : ι) (x y : Wave ι) :
    ⟪mixed u v x,y⟫_ℂ = ⟪x,mixed (-v) (-u) y⟫_ℂ := by
  rw [mixed,mixed,difference_flip,difference_flip]

theorem mixed_swap (a b u v : ι) (x : Wave ι) :
    mixed a b (mixed u v x) = mixed u v (mixed a b x) := by
  unfold mixed
  rw [difference_swap b u,difference_swap a u,difference_swap b v,difference_swap a v]

theorem mixed_sum (u v : κ → ι) (x : Wave ι)
    (h : ∀ i j, i ≠ j → mixed (u i) (v i) (mixed (u j) (v j) x) = 0) :
    ∑ i, ‖mixed (u i) (v i) x‖^2 ≤ 16 * ‖x‖^2 := by
  let Y (i : κ) := mixed (u i) (v i) x
  let Q (i : κ) := mixed (-(v i)) (-(u i)) (Y i)
  apply mixed_bound x Y Q
  · exact fun i => (mixed_flip (u i) (v i) x (Y i)).symm
  · exact fun i => mixed_norm _ _ _
  · intro i j hij
    rw [show Q j = mixed (-(v j)) (-(u j)) (Y j) from rfl,← mixed_flip]
    dsimp only [Q,Y]
    rw [mixed_swap (u j) (v j),h j i hij.symm,mixed,difference_zero,difference_zero,
      inner_zero_left]


#print axioms difference
#print axioms difference_apply
#print axioms difference_flip
#print axioms difference_bound
#print axioms difference_swap
#print axioms difference_zero
#print axioms mixed
#print axioms mixed_apply
#print axioms mixed_norm
#print axioms mixed_flip
#print axioms mixed_swap
#print axioms mixed_sum
end ADM.Gowdy.VolumeRotor
