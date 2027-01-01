import GowdyVolumeConvexSupport

/-! # A two-step first-field displacement

If the three coordinates agree, changing the middle one by two
field steps leaves the support. Changing a different site afterwards
cannot restore agreement with both neighbours. A further two steps
at the middle can restore agreement only by returning to the exact
starting configuration. This includes the alias at field size four.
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

variable {N m : ℕ}

def excursion (c : Config N m) : Config N m :=
  c + kick 1 (1,0) + kick 1 (1,0)

private theorem two_ne (hn : 3 ≤ N) : (2 : ZMod N) ≠ 0 := by
  intro h
  have he : ((2:ℕ) : ZMod N) = 0 := by simpa using h
  have hh := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) ((ZMod.natCast_eq_zero_iff _ _).mp he)
  omega

private theorem zero_ne (hn : 3 ≤ N) : (0 : ZMod N) ≠ 1 := by
  intro h
  apply two_ne hn
  rw [← one_add_one_eq_two,← h,add_zero]

private theorem two_ne_one (hn : 3 ≤ N) : (2 : ZMod N) ≠ 1 := by
  intro h
  apply zero_ne hn
  exact add_left_cancel (a := (1:ZMod N)) (by rw [add_zero,one_add_one_eq_two,h])

private theorem away (c : Config N m) {i : ZMod N} (hi : i ≠ 1) :
    excursion c i = c i := by
  simp [excursion,kick_apply,hi]

private theorem center_diff (hm : 3 ≤ m) (c : Config N m) :
    (excursion c 1).1 ≠ (c 1).1 := by
  simp only [excursion,Pi.add_apply,Prod.fst_add,kick_apply,ite_true,add_assoc,
    one_add_one_eq_two]
  intro he
  exact two_ne hm (add_left_cancel (a := (c 1).1) (by rw [add_zero,he]))

theorem excursion_off (hn : 3 ≤ N) (hm : 3 ≤ m) {c : Config N m} (hc : Matched c) :
    ¬ Matched (excursion c) := by
  intro he
  apply center_diff hm c
  rw [← he.1,away c (zero_ne hn),hc.1]

theorem excursion_other (hn : 3 ≤ N) (hm : 3 ≤ m) {c d : Config N m}
    (hc : Matched c) {j : ZMod N} (hj : j ≠ 1)
    (hd : ∀ i : ZMod N, i ≠ j → d i = excursion c i) : ¬ Matched d := by
  intro he
  apply center_diff hm c
  rw [← hd 1 hj.symm]
  by_cases h : j = 0
  · rw [← he.2,hd 2 (by rw [h]; exact two_ne hn),away c (two_ne_one hn),hc.2]
  rw [← he.1,hd 0 (Ne.symm h),away c (zero_ne hn),hc.1]

theorem excursion_twice (hn : 3 ≤ N) {c : Config N m} (hc : Matched c)
    (he : Matched (excursion (excursion c))) : excursion (excursion c) = c := by
  funext j
  by_cases hj : j = 1
  · subst j
    refine Prod.ext ?_ ?_
    · rw [← he.1,away _ (zero_ne hn),away _ (zero_ne hn),hc.1]
    simp [excursion,kick_apply]
  rw [away _ hj,away _ hj]

theorem Supported.excursion_sum (hn : 3 ≤ N) {x : Space N m} (hx : Supported x)
    {c : Config N m} (hc : x c ≠ 0) : x (excursion (excursion c)) + x c ≠ 0 := by
  by_cases he : Matched (excursion (excursion c))
  · rw [excursion_twice hn (hx c hc) he,← two_mul]
    exact mul_ne_zero two_ne_zero hc
  rw [hx.off he,zero_add]
  exact hc

#print axioms excursion
#print axioms excursion_off
#print axioms excursion_other
#print axioms excursion_twice
#print axioms Supported.excursion_sum

end ADM.Gowdy.VolumeConvex
