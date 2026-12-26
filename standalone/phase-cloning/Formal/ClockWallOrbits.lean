import Formal.ClockWallCycle

/-!
Arithmetic of the simultaneous step. Each orbit has length lcm(n,q).
The difference of position and color, reduced modulo gcd(n,q), labels
the distinct orbits. This also covers noncoprime sizes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

scoped instance period_ne (n q : ℕ) [NeZero n] [NeZero q] : NeZero (n.lcm q) :=
  ⟨(Nat.lcm_pos (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.pos_of_ne_zero (NeZero.ne q))).ne'⟩
scoped instance copies_ne (n q : ℕ) [NeZero n] : NeZero (n.gcd q) :=
  ⟨(Nat.gcd_pos_of_pos_left q (Nat.pos_of_ne_zero (NeZero.ne n))).ne'⟩

variable {n q : ℕ} [NeZero n] [NeZero q]

theorem length_ge (n q : ℕ) [NeZero n] [NeZero q] : n ≤ n.lcm q :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.dvd_lcm_left ..)

scoped instance period_large (n q : ℕ) [NeZero n] [NeZero q] [Fact (2 < n)] :
    Fact (2 < n.lcm q) := ⟨lt_of_lt_of_le (Fact.out : 2 < n) (length_ge ..)⟩

theorem twice [Fact (2 < n)] (e : (n:ZMod q) ≠ 0) : 2*n ≤ n.lcm q := by
  have r := Nat.dvd_lcm_right n q
  obtain ⟨k,h⟩ := Nat.dvd_lcm_left n q
  rw [h] at r ⊢
  have b : 2 ≤ k := by
    have d := length_ge n q
    rw [h] at d
    by_contra! l
    rcases show k = 0 ∨ k = 1 by omega with t|t
    · rw [t,mul_zero] at d
      exact NeZero.ne n (by omega)
    rw [t,mul_one] at r
    exact e ((ZMod.natCast_eq_zero_iff ..).mpr r)
  rw [mul_comm]; exact Nat.mul_le_mul_left _ b

def sector (r : Index n q) : ZMod (n.gcd q) :=
  ZMod.castHom (Nat.gcd_dvd_right n q) _ r.2 - ZMod.castHom (Nat.gcd_dvd_left n q) _ r.1

abbrev Orbit (n q : ℕ) := ZMod (n.gcd q) × ZMod (n.lcm q)

def unfoldAt (v : Orbit n q) : Index n q :=
  (ZMod.castHom (Nat.dvd_lcm_left n q) _ v.2,
   ZMod.castHom (Nat.dvd_lcm_right n q) _ v.2 + (v.1.val : ZMod q))

theorem label (v : Orbit n q) : sector (unfoldAt v) = v.1 := by
  rw [unfoldAt,sector]
  dsimp only
  rw [← ZMod.natCast_zmod_val v.2]
  simp only [map_natCast,map_add]
  rw [ZMod.natCast_zmod_val v.1]
  abel

theorem same_time {i j : ZMod (n.lcm q)}
    (d : ZMod.castHom (Nat.dvd_lcm_left n q) (ZMod n) i =
      ZMod.castHom (Nat.dvd_lcm_left n q) (ZMod n) j)
    (p : ZMod.castHom (Nat.dvd_lcm_right n q) (ZMod q) i =
      ZMod.castHom (Nat.dvd_lcm_right n q) (ZMod q) j) : i = j := by
  have a (m : ℕ) (k : m ∣ n.lcm q)
      (h : ZMod.castHom k (ZMod m) i = ZMod.castHom k (ZMod m) j) : m ∣ (i-j).val := by
    have t := congrArg (ZMod.castHom k (ZMod m)) (ZMod.natCast_zmod_val (i-j))
    rw [map_natCast,map_sub,h,sub_self] at t
    exact (ZMod.natCast_eq_zero_iff ..).mp t
  have b := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.lcm_dvd (a _ _ d) (a _ _ p))
  rw [ZMod.natCast_zmod_val,sub_eq_zero] at b
  exact b

theorem one_to_one : Function.Injective (unfoldAt (n:=n) (q:=q)) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  have k := congrArg sector h
  rw [label,label] at k
  change r = s at k
  subst s
  exact Prod.ext rfl (same_time (congrArg Prod.fst h) (add_right_cancel (congrArg Prod.snd h)))

def orbits (n q : ℕ) [NeZero n] [NeZero q] : Orbit n q ≃ Index n q :=
  Equiv.ofBijective unfoldAt ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨one_to_one,by simp [Orbit,Index,ZMod.card,Nat.gcd_mul_lcm]⟩)

theorem predecessor (r : ZMod (n.gcd q)) (t : ZMod (n.lcm q)) :
    orbits n q (r,t-1) = orbits n q (r,t) - 1 := by
  change unfoldAt (r,t-1) = unfoldAt (r,t) - 1
  rw [unfoldAt,unfoldAt]
  dsimp only
  rw [map_sub,map_sub,map_one,map_one,sub_add_eq_add_sub]
  rfl

end ClockNetwork.Wall
