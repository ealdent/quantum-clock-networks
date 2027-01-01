import GowdyVolumeConvexExcursion

/-! # A nonzero coefficient of the static kinetic operator

The coefficient at the displaced configuration receives a contribution
from the square of the middle first-field momentum alone. Both walks
returning to the support have the same sign, even if the two forward
field steps and two backward steps coincide.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open VolumeRotor VolumeMoving
open VolumeGraph (square spacing spacing_pos square_inner fixed diff)
open scoped InnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3400

variable {N m : ℕ} [NeZero N] [NeZero m]

variable {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar

private theorem other_zero (hn : 3 ≤ N) (hm : 3 ≤ m) {x : Space N m} (hx : Supported x)
    {c : Config N m} (hc : Matched c) {j : ZMod N} (hj : j ≠ 1) :
    square ((A).p j) x (excursion c) = 0 := by
  have he := hx.off (excursion_off hn hm hc)
  have hp : x (excursion c + kick j (1,0) + kick j (1,0)) = 0 := by
    refine hx.off (excursion_other hn hm hc hj ?_)
    intro i hi
    simp [kick_apply,hi]
  have hs : x (excursion c - kick j (1,0) - kick j (1,0)) = 0 := by
    refine hx.off (excursion_other hn hm hc hj ?_)
    intro i hi
    simp [kick_apply,hi]
  rw [square,(p_sa δ η hbar j).star_eq,ContinuousLinearMap.mul_apply,
    p_apply,p_apply,p_apply,add_sub_cancel_right,sub_add_cancel,hp,hs,he]
  ring

private theorem middle (hn : 3 ≤ N) (hm : 3 ≤ m) {x : Space N m} (hx : Supported x)
    {c : Config N m} (hc : Matched c) :
    square ((A).p 1) x (excursion c) =
      (-Complex.I * (factor N δ hbar:ℂ))^2 * (x (excursion (excursion c)) + x c) := by
  have he := hx.off (excursion_off hn hm hc)
  rw [square,(p_sa δ η hbar 1).star_eq,ContinuousLinearMap.mul_apply,
    p_apply,p_apply,p_apply,add_sub_cancel_right,sub_add_cancel,he]
  have hback : excursion c - kick 1 (1,0) - kick 1 (1,0) = c := by
    let e : Config N m := kick 1 (1,0)
    change c + e + e - e - e = c
    rw [add_sub_cancel_right,add_sub_cancel_right]
  rw [hback]
  change (-Complex.I * (factor N δ hbar:ℂ)) *
    ((-Complex.I * (factor N δ hbar:ℂ)) * (x (excursion (excursion c)) - 0) -
     (-Complex.I * (factor N δ hbar:ℂ)) * (0 - x c)) = _
  ring

theorem kinetic_excursion (hn : 3 ≤ N) (hm : 3 ≤ m) {x : Space N m} (hx : Supported x)
    {c : Config N m} (hc : Matched c) :
    T A x (excursion c) =
      ((2*Real.pi*spacing N : ℝ):ℂ) *
        ((-Complex.I * (factor N δ hbar:ℂ))^2 * (x (excursion (excursion c)) + x c)) := by
  have he (i : ZMod N) : kinetic A i x (excursion c) = square ((A).p i) x (excursion c) := by
    rw [kinetic,ContinuousLinearMap.add_apply,PiLp.add_apply,
      (hx.second_square (δ:=δ) (η:=η) (hbar:=hbar) i).off (excursion_off hn hm hc),add_zero]
  rw [T,ContinuousLinearMap.smul_apply,← Complex.coe_smul,PiLp.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply,VolumeRotor.sum_apply,Finset.sum_eq_single (1 : ZMod N)]
  · rw [he,middle hn hm hx hc]
  · intro j _ hj
    rw [he,other_zero hn hm hx hc hj]
  simp

theorem kinetic_excursion_ne (hn : 3 ≤ N) (hm : 3 ≤ m) (hd : δ ≠ 0) (hh : hbar ≠ 0)
    {x : Space N m} (hx : Supported x) {c : Config N m} (hc : x c ≠ 0) :
    T A x (excursion c) ≠ 0 := by
  have hF : factor N δ hbar ≠ 0 :=
    div_ne_zero hh (mul_ne_zero (mul_ne_zero two_ne_zero hd) (spacing_pos N).ne')
  have hg : 2 * Real.pi * spacing N ≠ 0 :=
    (mul_pos (by positivity : 0 < 2 * Real.pi) (spacing_pos N)).ne'
  rw [kinetic_excursion hn hm hx (hx c hc)]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hg) (mul_ne_zero
    (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hF))) (hx.excursion_sum hn hc))

/-- Already Vx = VTx = 0 suffices, independent of the second mesh. -/
theorem two_tests (hn : 3 ≤ N) (hm : 3 ≤ m) (hd : δ ≠ 0) (hh : hbar ≠ 0)
    {x : Space N m} (hv : V A x = 0) (ht : V A (T A x) = 0) : x = 0 := by
  have hs := matched_of_potential hd hv
  have hw := matched_of_potential hd ht
  ext c
  change x c = 0
  by_contra hc
  exact kinetic_excursion_ne (η:=η) hn hm hd hh hs hc
    (hw.off (excursion_off hn hm (hs c hc)))

#print axioms kinetic_excursion
#print axioms kinetic_excursion_ne
#print axioms two_tests

end ADM.Gowdy.VolumeConvex
