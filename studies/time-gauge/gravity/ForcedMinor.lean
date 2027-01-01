import ForcedMinorAction

/-! # Strict sign of the principal-symbol contraction on the torus

For the first two axes the complementary minor is the third metric
component divided by the determinant. Its sign follows directly from
the leading-minor conditions defining the configuration space.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

private theorem jacobi {q : Tensor R} (hs : Sym q) :
    cof q 0 0 * cof q 1 1 - (cof q 0 1)^2 = det q * q 2 2 := by
  change (q 1 1 * q 2 2 - q 1 2 * q 2 1) * (q 0 0 * q 2 2 - q 0 2 * q 2 0) -
    (q 1 2 * q 2 0 - q 1 0 * q 2 2)^2 = _
  rw [det,hs 1 0,hs 2 1,hs 2 0]
  ring

theorem minor_22 (z : Q) :
    (g z).b 0 0 * (g z).b 1 1 - ((g z).b 0 1)^2 = ((g z).w)^2 * (g z).q 2 2 := by
  have b : (g z).b = ((g z).w * (g z).w) • cof (g z).q := rfl
  rw [b]
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ = ((g z).w)^4 * (cof (g z).q 0 0 * cof (g z).q 1 1 - (cof (g z).q 0 1)^2) := by ring
    _ = ((g z).v * (g z).w)^2 * (((g z).w)^2 * (g z).q 2 2) := by
      rw [jacobi (g z).sq,← g_square]
      ring
    _ = _ := by rw [(g z).volume,one_pow,one_mul]

theorem minor_volume (z : Q) :
    ((g z).v)^2 * ((g z).b 0 0 * (g z).b 1 1 - ((g z).b 0 1)^2) = (g z).q 2 2 := by
  rw [minor_22,← mul_assoc,← mul_pow,(g z).volume,one_pow,one_mul]

private theorem positive_last (q : Tensor ℝ) (hs : Sym q) (ha : 0 < q 0 0)
    (hm : 0 < minor₂ q) (hd : 0 < det q) : 0 < q 2 2 := by
  have e : minor₂ q * (q 0 0 * q 2 2 - (q 0 2)^2) =
      q 0 0 * det q + (q 0 0 * q 1 2 - q 0 1 * q 0 2)^2 := by
    rw [minor₂,det,hs 1 0,hs 2 1,hs 2 0]
    ring
  have h : 0 < q 0 0 * q 2 2 - (q 0 2)^2 :=
    pos_of_mul_pos_right (e.symm ▸ add_pos_of_pos_of_nonneg (mul_pos ha hd) (sq_nonneg _)) hm.le
  exact pos_of_mul_pos_right (h.trans_le (sub_le_self _ (sq_nonneg _))) ha.le

theorem positive_q22 (z : Q) (x : Point) : 0 < eval x ((g z).q 2 2) := by
  let q : Tensor ℝ := fun i j => eval x ((g z).q i j)
  have hs : Sym q := fun i j => congrArg (eval x) ((g z).sq i j)
  have ha : 0 < q 0 0 := (admissible z).2.1 x
  have hm : 0 < minor₂ q := by
    have h : 0 < eval x (minor₂ (g z).q) := (admissible z).2.2.1 x
    rwa [minor₂,map_sub,map_mul,map_mul] at h
  have hd : 0 < det q := by
    have h : 0 < eval x (det (g z).q) := (admissible z).2.2.2 x
    simp only [det,map_add,map_sub,map_mul] at h
    exact h
  exact positive_last q hs ha hm hd

theorem minor_positive (z : Q) (x : Point) :
    0 < eval x ((g z).b 0 0 * (g z).b 1 1 - ((g z).b 0 1)^2) := by
  have h := positive_q22 z x
  rw [← minor_volume,map_mul,map_pow] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem axis_density (z : Q) (N f h : R) :
    Symbol.contract (axis_principal (g z) 0 f) (Symbol.A (g z) N (axis_principal (g z) 1 h)) =
      -4*N*f*h*(g z).w*(g z).q 2 2 := by
  rw [axis_contract,← neg_sub,minor_22]
  calc
    _ = ((g z).v * (g z).w) * (-4*N*f*h*(g z).w*(g z).q 2 2) := by ring
    _ = _ := by rw [(g z).volume,one_mul]

theorem axis_pointwise_negative (z : Q) (x : Point) :
    eval x (Symbol.contract (axis_principal (g z) 0 1)
      (Symbol.A (g z) 1 (axis_principal (g z) 1 1))) < 0 := by
  rw [axis_contract,← neg_sub,mul_one,mul_one,mul_one,map_mul,map_mul,map_ofNat,map_neg,mul_neg]
  exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) (g_positive z x)) (minor_positive z x))

theorem axis_negative (z : Q) :
    avg (Symbol.contract (axis_principal (g z) 0 1)
      (Symbol.A (g z) 1 (axis_principal (g z) 1 1))) < 0 := by
  rw [← neg_pos,← map_neg]
  exact avg_pos _ (fun x => by rw [map_neg]; exact neg_pos.mpr (axis_pointwise_negative z x))

#print axioms minor_22
#print axioms minor_volume
#print axioms positive_q22
#print axioms minor_positive
#print axioms axis_density
#print axioms axis_pointwise_negative
#print axioms axis_negative
end ADM.Quantum.Forced
