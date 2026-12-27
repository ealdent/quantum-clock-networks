import Formal.ClockCloningComparison

/-!
Equality needs a full-sized row at every residue. This fixes even the integer shift, up to the tie between the two middle levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

def Large (s : Shift d) := ∀ q, (groupAt s q).card = Witness.count q

theorem zero_row {s : Shift d} (g : Large s) : (s.val:ℝ) = ((residue s).val:ℝ) := by
  have h := g 0
  simp only [groupAt,zero_add,ZMod.val_zero,Nat.cast_zero,neg_zero] at h
  by_contra t
  rw [if_neg t,wraps_card,Witness.count,ZMod.val_zero] at h
  have p := NeZero.pos d
  omega

theorem wrap_rule {s : Shift d} (g : (s.val:ℝ) = ((residue s).val:ℝ)) (q : ZMod d) :
    groupAt s q = if q.val + (residue s).val < d then stays q else wraps q := by
  rw [groupAt,g,ZMod.val_add]
  have u := q.val_lt
  have v := (residue s).val_lt
  split_ifs with a b c
  · rfl
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.cast_sub (by omega),
      Nat.cast_add] at a
    linarith [Ensemble.dp d]
  · rw [Nat.mod_eq_of_lt c,Nat.cast_add] at a
    exact False.elim (a (by ring))
  rfl

theorem near_center {s : Shift d} (g : Large s) :
    (residue s).val = middle d ∨ (residue s).val = d/2 := by
  have v := (residue s).val_lt
  have m := g (center d)
  rw [wrap_rule (zero_row g),center_val,Witness.count,center_val] at m
  split at m
  · by_cases e : middle d = 0
    · unfold middle at *
      omega
    let q : ZMod d := ↑(d - middle d)
    have l : q.val = d - middle d := ZMod.val_natCast_of_lt (by unfold middle at *;omega)
    have r := g q
    rw [wrap_rule (zero_row g),l,Witness.count,l] at r
    split at r
    · rw [stays_card,l] at r
      unfold middle at *
      omega
    unfold middle at *
    omega
  rw [wraps_card,center_val] at m
  unfold middle at *
  omega

theorem centered {s : Shift d} (g : Large s) :
    s = shiftAt d false ∨ s = shiftAt d true := by
  have h (b : Bool) (v : (residue s).val = (tag d b).val) : s = shiftAt d b := by
    apply Subtype.ext
    rw [← Int.cast_inj (α:=ℝ)]
    rw [zero_row g,value_tag,v]
  rcases near_center g with u|u
  · exact Or.inl (h false (u.trans center_val.symm))
  exact Or.inr (h true (u.trans upper_val.symm))

end ClockNetwork.Cloning
