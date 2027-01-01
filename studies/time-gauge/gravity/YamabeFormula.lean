import YamabeVariation

/-! Finite conformal law in dimension three, for the scalar curvature
computed from the Levi-Civita connection of each ADM configuration. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open ShapeTime
open Half (Positive)
open Filter
open scoped Topology

open Set

def potential (z : Q) (u : R) (x : Point) (t : ℝ) : ℝ :=
  eval x (K (path z u t)) / (eval x (ShapeTime.segment u t)) ^ 2 +
    8 * eval x (lap z u) * (t / eval x (ShapeTime.segment u t))

private theorem algebra {b : ℝ} (hb : b ≠ 0) (t k l a : ℝ) (e : b = 1 + t*a) :
    ((2*a*b⁻¹*k - 8*l)*b^2 - k*(2*b*a)) / (b^2)^2 +
      8*l * ((1*b - t*a)/b^2) = 0 := by
  field_simp
  rw [e]
  ring

theorem potential_constant {u : R} (hu : Positive u) (z : Q) (x : Point)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (potential z u x) 0 t := by
  have hp := segment_pos hu ht
  have h := path_derivative z hp x
  have ds : HasDerivAt (fun s => eval x (ShapeTime.segment u s)) (eval x (u-1)) t := by
    simp only [ShapeTime.segment,map_add,map_smul,map_one,smul_eq_mul]
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (eval x (u-1))).const_add 1
  have k := (h.div (ds.pow 2) (pow_ne_zero 2 (hp x).ne')).add
    (((hasDerivAt_id' t).div ds (hp x).ne').const_mul (8 * eval x (lap z u)))
  convert k using 1
  simp only [factor,map_mul,map_ofNat,inv_eq hp,Pi.pow_apply,pow_one,Nat.cast_ofNat,
    show (2:ℕ) - 1 = 1 by rfl]
  symm
  exact algebra (hp x).ne' t _ _ _ (by rw [ShapeTime.segment,map_add,map_one,map_smul,smul_eq_mul])

theorem K_conformal {u : R} (hu : Positive u) {y z : Q} (hq : (g y).q = (u^4) • (g z).q) :
    K y = u^2 * K z - 8 * u * lap z u := by
  have he : K (path z u 1) = K y := by
    have e := g_ext (y:=path z u 1) (z:=y) (by rw [path_one z hu,conformal_q,hq])
    rw [K,K,e]
  apply eval_ext
  intro x
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope (potential z u x) (fun _ => 0)
    zero_lt_one (fun s hs => (potential_constant hu z x s hs).continuousAt.continuousWithinAt)
      (fun s hs => potential_constant hu z x s (Ioo_subset_Icc_self hs))
  have e := (sub_eq_zero.mp (by simpa only [sub_zero,div_one] using h.symm :
    potential z u x 1 - potential z u x 0 = 0))
  simp only [potential,he,path_zero,ShapeTime.segment,one_smul,add_sub_cancel,zero_smul,
    add_zero,mul_zero,map_one,one_pow,div_one] at e
  rw [map_sub,map_mul,map_pow,map_mul,map_mul,map_ofNat]
  have hp := (hu x).ne'
  field_simp at e
  linarith

theorem ric_conformal {u : R} (hu : Positive u) {y z : Q} (hq : (g y).q = (u^4) • (g z).q) :
    u^5 * (g y).ric = u * (g z).ric - 8 * (g z).w * lap z u := by
  have h := K_conformal hu hq
  rw [K,K,scale_volume hu hq] at h
  apply eval_ext
  intro x
  have e := congrArg (eval x) h
  have ev := congrArg (eval x) ((g z).volume)
  simp only [map_sub,map_mul,map_pow,map_ofNat,map_one] at e ev ⊢
  apply mul_left_cancel₀ (mul_ne_zero (hu x).ne' (g_positive z x).ne')
  linear_combination e + (8 * eval x u * eval x (lap z u)) * ev

#print axioms K_conformal
#print axioms ric_conformal
end ADM.Quantum.Yamabe
