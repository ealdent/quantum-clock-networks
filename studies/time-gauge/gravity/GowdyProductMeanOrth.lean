import GowdyProductMeanBase

/-! # Orthogonal centered fluctuations for states with a vacuum tail -/

noncomputable section
namespace ADM.Gowdy.Product
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def fluctuation (h : Vacuum H) (W : Op H) (n : ℕ) : Space h →L[ℂ] Space h :=
  (one h W n).toLinearIsometry.toContinuousLinearMap -
    ⟪h.val,W h.val⟫_ℂ • ContinuousLinearMap.id ℂ (Space h)

theorem fluctuation_apply (h : Vacuum H) (W : Op H) (n : ℕ) (x : Space h) :
    fluctuation h W n x = one h W n x - ⟪h.val,W h.val⟫_ℂ • x := rfl

private theorem reflection_odd {h : Vacuum H} (n : ℕ) (W : Op H) (x : Space h) :
    let R := one h (mirror h.val) n
    let D := fluctuation h W n
    R (D (x + R x)) = -D (x + R x) := by
  let R := one h (mirror h.val) n
  let D := fluctuation h W n
  have hd : Continuous (fun y => D (y + R y)) :=
    D.continuous.comp (continuous_id.add R.continuous)
  refine induction (P := fun y => R (D (y + R y)) = -D (y + R y)) x
    (isClosed_eq (R.continuous.comp hd) hd.neg) ?_ (by simp) ?_ ?_
  · intro f
    have hr (v : H) : R (slot f n v) = slot f n (mirror h.val v) := site_slot _ _ _ _
    have he : ket f + R (ket f) = (2 * ⟪h.val,f.val n⟫_ℂ) • slot f n h.val := by
      rw [← slot_self f n,hr,← map_add,mirror_apply _ h.property,add_sub_cancel,map_smul]
    let v := W h.val - ⟪h.val,W h.val⟫_ℂ • h.val
    have hv : mirror h.val v = -v := by
      rw [mirror_apply _ h.property]
      have hz : ⟪h.val,v⟫_ℂ = 0 := by
        rw [show v = _ from rfl,inner_sub_right,inner_smul_right,vacuum_inner,mul_one,sub_self]
      rw [hz,mul_zero,zero_smul,zero_sub]
    have ht : D (slot f n h.val) = slot f n v := by
      unfold D v
      rw [fluctuation_apply,one,site_slot,map_sub,map_smul]
    rw [he,map_smul,map_smul,ht,hr,hv,map_neg,smul_neg]
  · intro y z hy hz
    rw [map_add R y z,add_add_add_comm y z (R y) (R z),map_add,map_add,hy,hz,neg_add]
  · intro c y hy
    rw [map_smul,← smul_add,map_smul,map_smul,hy,smul_neg]

private theorem odd_orthogonal {h : Vacuum H} {n : ℕ} {x y : Space h}
    (hx : one h (mirror h.val) n x = x) (hy : one h (mirror h.val) n y = -y) :
    ⟪x,y⟫_ℂ = 0 := by
  have he := (one h (mirror h.val) n).inner_map_map x y
  rw [hx,hy,inner_neg_right] at he
  linear_combination (-1/2 : ℂ) * he

variable {h : Vacuum H} {M : ℕ} {x : Space h}

theorem TailVacuum.odd (hx : TailVacuum h M x) (W : Op H) {n : ℕ} (hn : M ≤ n) :
    one h (mirror h.val) n (fluctuation h W n x) = -fluctuation h W n x := by
  have he := reflection_odd n W x
  dsimp only at he
  rw [hx n hn,← two_smul ℂ,map_smul,map_smul,← smul_neg] at he
  exact smul_right_injective (Space h) (by norm_num : (2:ℂ) ≠ 0) he

theorem TailVacuum.orthogonal (hx : TailVacuum h M x) (W : Op H)
    {n m : ℕ} (hn : M ≤ n) (hne : n ≠ m) :
    ⟪fluctuation h W m x,fluctuation h W n x⟫_ℂ = 0 := by
  refine odd_orthogonal ?_ (hx.odd W hn)
  have hc : one h (mirror h.val) n (one h W m x) =
      one h W m (one h (mirror h.val) n x) := site_commute h hne _ _ x
  rw [fluctuation_apply,map_sub,map_smul,hc,hx n hn]

theorem TailVacuum.variance (hx : TailVacuum h M x) (W : Op H)
    {n : ℕ} (hn : M ≤ n) :
    ‖fluctuation h W n x‖^2 = (1-‖⟪h.val,W h.val⟫_ℂ‖^2) * ‖x‖^2 := by
  have ho := odd_orthogonal (hx n hn) (hx.odd W hn)
  let z := ⟪h.val,W h.val⟫_ℂ
  have he := norm_add_sq (𝕜 := ℂ) (z • x) (fluctuation h W n x)
  rw [inner_smul_left,ho,mul_zero,map_zero,mul_zero,add_zero,norm_smul] at he
  have hw : z • x + fluctuation h W n x = one h W n x := by
    rw [fluctuation_apply,add_sub_cancel]
  rw [hw,LinearIsometryEquiv.norm_map,mul_pow] at he
  unfold z at he
  linarith only [he]

#print axioms fluctuation
#print axioms fluctuation_apply
#print axioms TailVacuum.odd
#print axioms TailVacuum.orthogonal
#print axioms TailVacuum.variance

end ADM.Gowdy.Product
