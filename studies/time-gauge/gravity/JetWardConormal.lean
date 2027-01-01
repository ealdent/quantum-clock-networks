import JetWardSlots

/-! # The first-order transformation of a sine or cosine difference -/
noncomputable section
namespace ADM.Quantum.JetWard.Slots
open TorusSpace
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1180000

variable {ι : Type} {V : Type*} [AddCommGroup V] [Module ℝ V]
  (A : Slots ι V) (i : ι) {n : ℕ} {x : V}

private theorem radial_id (t : R) (v : V) :
    A.gap i t (A.gap i t v) =
      A.gap i (t*t) v - (2:ℝ) • A.m A.o t (A.gap i t v) := by
  rw [A.gap_prod,A.gap_apply i t (A.gap i t v)]
  module

theorem radial (hx : x ∈ A.layer n) :
    A.m A.o s (A.gap i s x) + A.m A.o c (A.gap i c x) ∈ A.layer (n+2) := by
  have h := (A.layer (n+2)).smul_mem (-1/2:ℝ)
    ((A.layer (n+2)).add_mem (A.double i .sin .sin hx) (A.double i .cos .cos hx))
  have e : A.gap i (s*s) x + A.gap i (c*c) x = 0 := by
    rw [← A.gap_add,← sq,← sq,show s^2+c^2 = 1 from circle 0,gap_apply,map_one,map_one,
      Module.End.one_apply,sub_self]
  rw [A.radial_id,A.radial_id,show A.gap i (s*s) x = -A.gap i (c*c) x from
    eq_neg_of_add_eq_zero_left e] at h
  convert h using 1
  module

private theorem oriented {h t : R} (hh : Trig h) (ht : Coord t) (hx : x ∈ A.layer n) :
    A.m A.o (d t) (A.gap i h x) - A.m A.o (d h) (A.gap i t x) ∈ A.layer (n+2) := by
  induction hh with
  | zero =>
    simp only [gap_apply,map_zero,LinearMap.zero_apply,sub_self,Submodule.zero_mem]
  | one =>
    rw [d_one,A.gap_apply i 1,map_one,map_one,Module.End.one_apply,sub_self,
      map_zero,map_zero,LinearMap.zero_apply,sub_self]
    exact Submodule.zero_mem _
  | sin =>
    cases ht with
    | sin => rw [sub_self]; exact Submodule.zero_mem _
    | cos =>
      rw [dc,ds,A.neg_m]
      convert (A.layer _).neg_mem (A.radial i hx) using 1
      abel
  | cos =>
    cases ht with
    | sin =>
      rw [ds,dc,A.neg_m,sub_neg_eq_add,add_comm (A.m A.o c _)]
      exact A.radial i hx
    | cos => rw [sub_self]; exact Submodule.zero_mem _

  | add _ _ ih ik =>
    rw [A.gap_add,map_add,map_add,map_add,LinearMap.add_apply]
    convert (A.layer _).add_mem ih ik using 1
    abel
  | neg _ ih =>
    rw [A.gap_neg,map_neg,map_neg,A.neg_m]
    convert (A.layer _).neg_mem ih using 1
    abel
  | @mul a b ha hb ih ik =>
    have g := A.coefficient A.o (d t) (A.double i ha hb hx)
    have v := (A.layer _).add_mem ((A.layer _).add_mem (A.coefficient A.o b ih)
      (A.coefficient A.o a ik)) g
    have e := A.gap_prod i a b x
    rw [show A.m i a (A.gap i b x) = A.gap i a (A.gap i b x) +
        A.m A.o a (A.gap i b x) by rw [A.gap_apply i a,sub_add_cancel]] at e
    rw [e,d_mul,map_add,map_add,map_add,LinearMap.add_apply]
    convert v using 1
    simp only [map_sub,A.mult,mul_comm b (d t),mul_comm a (d t),mul_comm b (d a)]
    abel

/-- The commutator with a relative shift differentiates the shift
amplitude once, modulo a second difference. -/
theorem conormal {h t : R} (hh : Trig h) (ht : Coord t) (hx : x ∈ A.layer n) :
    A.gap i (h*d t) x - A.m A.o h (A.gap i (d t) x) -
      A.m A.o (d h) (A.gap i t x) ∈ A.layer (n+2) := by
  have e := (A.layer _).add_mem (A.double i hh ht.trig.diff hx) (A.oriented i hh ht hx)
  rw [A.gap_prod]
  convert e using 1
  rw [A.gap_apply i h (A.gap i (d t) x)]
  abel

#print axioms radial
#print axioms conormal
end ADM.Quantum.JetWard.Slots
