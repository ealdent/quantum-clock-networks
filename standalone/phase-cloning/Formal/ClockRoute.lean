import Formal.ClockDelivery
import Formal.ClockSignal

/-!
Equip the ring with a clockwise route from sender i to receiver j.
The particle reaches j exactly on the forward part of the classical
response event. All reverse and incomplete histories remain in the state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Carrier Relation

def lane (i j : ZMod n) : Lane (ZMod n) i j where
  step u v := v = u+1 ∧ v ≠ i ∧ u ≠ j
  start _ h := h.2.1 rfl
  finish _ h := h.2.2 rfl
  singleIn a b := add_right_cancel (a.1.symm.trans b.1)
  singleOut a b := a.1.trans b.1.symm

variable {i j k t : ZMod n} {g : Gap n}

theorem on_arm (r : ReflTransGen (Goes (lane i j) (word t g)) i k) :
    k = i ∨ pos t i < pos t k ∧ pos t k ≤ lo g := by
  induction r with
  | refl => exact Or.inl rfl
  | @tail u v _ m ih =>
    have p : v = u+1 := m.1.1
    have a := (word_sees ..).mp m.2
    have e : u = v-1 := by rw [p,add_sub_cancel_right]
    rw [e,arrow_prev] at a
    have n : t ≠ v := fun h => by rw [h,here] at a; omega
    have step := pred_step n
    rw [← e] at step
    rcases ih with rfl|z
    · right; omega
    right; omega

theorem along_arm (a : direct t g i j) (loi : pos t i ≤ pos t k) (hij : pos t k ≤ pos t j) :
    ReflTransGen (Goes (lane i j) (word t g)) i k := by
  have limit := ((direct_iff ..).mp a).1
  induction k using (measure (pos t)).wf.induction with
  | h k ih =>
    rcases loi.eq_or_lt with h|h
    · rw [pos_inj t h]
    have n : t ≠ k := by rintro rfl; rw [here] at h; omega
    have p := pred_step n
    have b : k ≠ i := by rintro rfl; omega
    have d : k-1 ≠ j := by intro eq; rw [eq] at p; omega
    have m : Goes (lane i j) (word t g) (k-1) k :=
      ⟨⟨(sub_add_cancel ..).symm,b,d⟩,(word_sees ..).mpr ((arrow_prev ..).mpr ⟨by omega,by omega⟩)⟩
    exact (ih (k-1) (show pos t (k-1) < pos t k by omega) (by omega) (by omega)).tail m

theorem route_iff (e : i ≠ j) :
    EndAt (lane i j) (word t g) j ↔ direct t g i j := by
  rw [delivered]
  constructor
  · intro r
    have q := (on_arm r).resolve_left e.symm
    exact (direct_iff ..).mpr ⟨q.2,q.1.le⟩
  intro p; exact along_arm p ((direct_iff ..).mp p).2 le_rfl

theorem delivery_sum {B : Type} [Fintype B] (f : Policy (graph n) B) (e : i ≠ j) :
    success (lane i j) f = ((n+1-pos i j).choose 3 : ℝ) / casesCount n := by
  let hit (z : Pattern (graph n)) : ℕ :=
    if EndAt (lane i j) (answer (track n) f z).val.2 j then 1 else 0
  have simpler (z : Pattern (graph n)) : hit z = if EndAt (lane i j) z.val.2 j then 1 else 0 := by
    have s : Same (answer (track n) f z).val.2 z.val.2 := decode_shape f (diagram (track n) z)
    unfold hit
    rw [same_end s]
  have eval (t : ZMod n) (g : Gap n) :
      hit (choose t (some g)) = if direct t g i j then 1 else 0 := by
    rw [simpler]
    change (if EndAt (lane i j) (word t g) j then (1:ℕ) else 0) = _
    rw [route_iff e]
  have miss (t : ZMod n) : hit (choose t none) = 0 := by
    rw [simpler]
    exact if_neg fun h => e ((initial (lane i j) (graph n) Unit).unique h)
  have s : (∑ z, hit z) = (n+1-pos i j).choose 3 := by
    rw [← Equiv.sum_comp (pictures n) hit,Fintype.sum_prod_type]
    change (∑ t, ∑ g : Option (Gap n), hit (choose t g)) = _
    simp only [Fintype.sum_option,miss,zero_add,eval]
    rw [sum_comm]
    simp only [fixed_direct,tally]
  rw [arrives (track n),Token.sample (track n),pattern_count]
  change (↑(∑ z, hit z) : ℝ) / casesCount n = _
  rw [s]

theorem shorter_route {B : Type} [Fintype B] (f : Policy (graph n) B) (e : i ≠ j)
    (short : pos i j ≤ pos j i) : 1/28 ≤ success (lane i j) f := by
  have h := persistent_signal e
  rw [dark_signal e,sub_zero,signal_count e,if_pos rfl,Nat.cast_add] at h
  have c : ((n+1-pos j i).choose 3 : ℝ) ≤ ((n+1-pos i j).choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le_sub_left short (n+1))
  have h' := div_le_div_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) (casesCount n))
  rw [delivery_sum f e]
  rw [add_div] at h
  linarith

end ClockNetwork.Circle
