import GowdyVolumeGraphRotor

/-! # Wider tests on the field mesh
A displacement of 2r steps can be taken without cancellation through
the cyclic boundary as long as 4r ≤ m.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

variable {r : ℕ}

def hop (i : ZMod N) (r : ℕ) : Config N m :=
  r • (oneKick i + oneKick i)

omit [NeZero N] [NeZero m] in
private theorem signed_distance (hm : 4*r ≤ m) {x x' : ZMod m}
    (hx : x' = x + (r:ZMod m)*2) (y : ZMod m) :
    (r:ℤ) ≤ |y.valMinAbs - x.valMinAbs| ∨
    (r:ℤ) ≤ |y.valMinAbs - x'.valMinAbs| := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h.1
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h.2
  let d : ℤ := r*2 - (x'.valMinAbs - x.valMinAbs)
  have hd : (d : ZMod m) = 0 := by
    simp only [d,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
      ZMod.coe_valMinAbs,hx,add_sub_cancel_left,sub_self]
  have hz : 0 < d := by unfold d; omega
  have hv := Int.le_of_dvd hz ((ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hd)
  unfold d at hv
  omega

omit [NeZero N] [NeZero m] in
theorem hop_separates (hN : 2 ≤ N) (hm : 4*r ≤ m) (i : ZMod N) (c : Config N m) :
    let d : Config N m := c + hop i r
    (r:ℤ) ≤ |(c (i+1)).1.valMinAbs - (c i).1.valMinAbs| ∨
    (r:ℤ) ≤ |(d (i+1)).1.valMinAbs - (d i).1.valMinAbs| := by
  have hn : (1 : ZMod N) ≠ 0 := by
    have h : ((1:ℕ) : ZMod N) ≠ 0 :=
      fun e => (not_le.mpr hN) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    simpa using h
  have hi : i + 1 ≠ i := fun e => hn (add_eq_left.mp e)
  have hnext : (c + hop i r : Config N m) (i+1) = c (i+1) := by
    simp [hop,oneKick,kick_apply,hi]
  have hnow : ((c + hop i r : Config N m) i).1 = (c i).1 + (r:ZMod m)*2 := by
    simp only [hop,oneKick,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.smul_fst,kick_apply,
      if_true,one_add_one_eq_two]
    rw [nsmul_eq_mul]
  dsimp only
  rw [hnext]
  exact signed_distance hm hnow (c (i+1)).1

omit [NeZero N] [NeZero m] in
private theorem scaled_readQ {i j : ZMod N} (c : Config N m)
    (h : (r:ℤ) ≤ |(c j).1.valMinAbs - (c i).1.valMinAbs|) :
    |(r:ℝ)*δ| ≤ |readQ δ j c - readQ δ i c| := by
  have hv : (r:ℝ) ≤ |((c j).1.valMinAbs : ℝ) - ((c i).1.valMinAbs : ℝ)| := by
    exact_mod_cast h
  rw [readQ,readQ,← mul_sub,mul_comm (r:ℝ),abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (r:ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

theorem hop_gradient (i : ZMod N) (x : Space N m) (c : Config N m)
    (h : (r:ℤ) ≤ |(c (i+1)).1.valMinAbs - (c i).1.valMinAbs|) :
    (Real.exp b * ((r:ℝ)*δ))^2 * ‖x c‖^2 ≤
      spacing N ^ 2 * ‖(Real.exp b • diff (A).q i x) c‖^2 := by
  have hh := (spacing_pos N).ne'
  rw [PiLp.smul_apply,diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    PiLp.smul_apply,PiLp.sub_apply,q_apply,q_apply,← sub_mul,← Complex.ofReal_sub,
    norm_smul,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_pow (Real.exp b),mul_pow |Real.exp b|,mul_pow |(spacing N)⁻¹|,
    sq_abs,sq_abs,inv_pow]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (scaled_readQ δ c h) 2
  rw [sq_abs] at hb
  rw [mul_pow |readQ δ (i+1) c - readQ δ i c|]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  field_simp

#print axioms hop
#print axioms hop_separates
#print axioms hop_gradient

end ADM.Gowdy.VolumeGraph
