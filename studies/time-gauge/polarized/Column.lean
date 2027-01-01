import Relations
import Poles
import Mathlib.Tactic.LinearCombination

/- States made of the last entry `T^{22}` alone, one letter for each point of a finite set. What the operators of the first row do to them is given by fractions with poles at the points. -/
namespace Column
open Weave Relations Poles

/-- A step away from a point. -/
theorem apart' {u k : Right} (h : u ≠ k) : k.1 - u.1 ≠ 0 := apart h.symm

/-- Letters `T^{22}` can be exchanged. -/
theorem last_comm (z x : Right) (q : State) : entry true true z (entry true true x q) = entry true true x (entry true true z q) := by
  have a := order z x true true true true q
  have b := order x z true true true true q
  have e : (2 : ℂ) • entry true true z (entry true true x q) = (2 : ℂ) • entry true true x (entry true true z q) := by
    linear_combination (norm := module) a - b
  exact smul_right_injective _ two_ne_zero e

/-- A letter `T^{22}` goes past a letter `T^{12}`. -/
theorem last_upper {x u : Right} (h : x ≠ u) (q : State) : entry true true x (entry false true u q) = (1 + 1 / (x.1 - u.1)) • entry false true u (entry true true x q) - (1 / (x.1 - u.1)) • entry false true x (entry true true u q) := by
  have a := order x u true true false true q
  have ne := apart h
  have : entry true true x (entry false true u q) = (1 / (x.1 - u.1)) • ((x.1 - u.1) • entry true true x (entry false true u q)) := by rw [smul_smul, one_div_mul_cancel ne, one_smul]
  rw [this, eq_sub_of_add_eq a]
  match_scalars <;> field_simp

/-- A letter `T^{21}` goes past a letter `T^{22}`. -/
theorem lower_last {z x : Right} (h : z ≠ x) (q : State) : entry true false z (entry true true x q) = (1 - 1 / (z.1 - x.1)) • entry true true x (entry true false z q) + (1 / (z.1 - x.1)) • entry true true z (entry true false x q) := by
  have a := order z x true false true true q
  have b := order x z true false true true q
  have ne := apart h
  have k : ((z.1 - x.1) ^ 2) • entry true false z (entry true true x q) = ((z.1 - x.1) ^ 2 - (z.1 - x.1)) • entry true true x (entry true false z q) + (z.1 - x.1) • entry true true z (entry true false x q) := by
    linear_combination (norm := module) (z.1 - x.1 - 1) • a - b
  have : entry true false z (entry true true x q) = (1 / (z.1 - x.1) ^ 2) • (((z.1 - x.1) ^ 2) • entry true false z (entry true true x q)) := by rw [smul_smul, one_div_mul_cancel (pow_ne_zero 2 ne), one_smul]
  rw [this, k]
  match_scalars <;> field_simp

/-- One letter `T^{22}` for each point. -/
noncomputable def column (B : Finset Right) : State := B.toList.foldr (fun z q => entry true true z q) vac

@[simp] theorem column_empty : column ∅ = vac := by simp [column]

variable [DecidableEq Right]

theorem column_insert {B : Finset Right} {z : Right} (h : z ∉ B) : column (insert z B) = entry true true z (column B) := by
  haveI : LeftCommutative fun (z : Right) (q : State) => entry true true z q := ⟨last_comm⟩
  rw [column, (Finset.toList_insert h).foldr_eq, List.foldr_cons, column]

theorem column_erase {B : Finset Right} {z : Right} (h : z ∈ B) : entry true true z (column (B.erase z)) = column B := by
  rw [← column_insert (Finset.notMem_erase z B), Finset.insert_erase h]

/-- **A letter `T^{21}` in front of a column.** -/
theorem off_column (B : Finset Right) : ∀ {z : Right}, z ∉ B → entry true false z (column B) = ratio B z.1 • entry false true z (column B) + ∑ u ∈ B, (2 * weight B u / (z.1 - u.1)) • entry false true u (column (insert z (B.erase u))) := by
  induction B using Finset.induction_on with
  | empty => intro z _; simp [ratio, off]
  | insert x B h ih =>
    intro z hz
    have zx : z ≠ x := fun e => hz (e ▸ Finset.mem_insert_self _ _)
    have zB : z ∉ B := fun m => hz (Finset.mem_insert_of_mem m)
    have a := apart zx
    have zu : ∀ u ∈ B, z.1 - u.1 ≠ 0 := fun u hu => apart fun e => zB (e ▸ hu)
    have xu : ∀ u ∈ B, x.1 - u.1 ≠ 0 := fun u hu => apart fun e => h (e ▸ hu)
    -- the letters go past the holes
    have one : ∀ u ∈ B, entry true true x (entry false true u (column (insert z (B.erase u)))) = (1 + 1 / (x.1 - u.1)) • entry false true u (column (insert z (insert x (B.erase u)))) - (1 / (x.1 - u.1)) • entry false true x (column (insert z B)) := fun u hu => by
      have ux : x ≠ u := fun e => h (e ▸ hu)
      have x' : x ∉ insert z (B.erase u) := fun m => (Finset.mem_insert.mp m).elim (fun e => zx e.symm) fun m => h (Finset.mem_of_mem_erase m)
      have u' : u ∉ insert z (B.erase u) := fun m => (Finset.mem_insert.mp m).elim (fun e => zB (e ▸ hu)) fun m => Finset.notMem_erase u B m
      rw [last_upper ux, ← column_insert x', ← column_insert u', Finset.insert_comm x z, Finset.insert_comm u z, Finset.insert_erase hu]
    have two : ∀ u ∈ B, entry true true z (entry false true u (column (insert x (B.erase u)))) = (1 + 1 / (z.1 - u.1)) • entry false true u (column (insert z (insert x (B.erase u)))) - (1 / (z.1 - u.1)) • entry false true z (column (insert x B)) := fun u hu => by
      have uz : z ≠ u := fun e => zB (e ▸ hu)
      have z' : z ∉ insert x (B.erase u) := fun m => (Finset.mem_insert.mp m).elim zx fun m => zB (Finset.mem_of_mem_erase m)
      have u' : u ∉ insert x (B.erase u) := fun m => (Finset.mem_insert.mp m).elim (fun e => h (e ▸ hu)) fun m => Finset.notMem_erase u B m
      rw [last_upper uz, ← column_insert z', ← column_insert u', Finset.insert_comm u x, Finset.insert_erase hu]
    have xz := apart zx.symm
    have K : ∑ u ∈ B, 2 * weight B u / ((z.1 - u.1) * (x.1 - u.1)) = (ratio B x.1 - ratio B z.1) / (x.1 - z.1) := by
      rw [eq_div_iff xz, mul_comm]
      exact poles_two B zu xu
    have s1 : ∑ u ∈ B, (2 * weight B u / (z.1 - u.1)) • entry true true x (entry false true u (column (insert z (B.erase u)))) =
        ∑ u ∈ B, (2 * weight B u / (z.1 - u.1) * (1 + 1 / (x.1 - u.1))) • entry false true u (column (insert z (insert x (B.erase u)))) - ((ratio B x.1 - ratio B z.1) / (x.1 - z.1)) • entry false true x (column (insert z B)) := by
      rw [← K, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have a := zu u hu
      have b := xu u hu
      rw [one u hu]
      match_scalars <;> field_simp
    have s2 : ∑ u ∈ B, (2 * weight B u / (x.1 - u.1)) • entry true true z (entry false true u (column (insert x (B.erase u)))) =
        ∑ u ∈ B, (2 * weight B u / (x.1 - u.1) * (1 + 1 / (z.1 - u.1))) • entry false true u (column (insert z (insert x (B.erase u)))) - ((ratio B x.1 - ratio B z.1) / (x.1 - z.1)) • entry false true z (column (insert x B)) := by
      rw [← K, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have a := zu u hu
      have b := xu u hu
      rw [two u hu]
      match_scalars <;> field_simp
    have s3 : ∑ u ∈ B, (2 * weight (insert x B) u / (z.1 - u.1)) • entry false true u (column (insert z ((insert x B).erase u))) =
        (1 - 1 / (z.1 - x.1)) • ∑ u ∈ B, (2 * weight B u / (z.1 - u.1) * (1 + 1 / (x.1 - u.1))) • entry false true u (column (insert z (insert x (B.erase u)))) +
        (1 / (z.1 - x.1)) • ∑ u ∈ B, (2 * weight B u / (x.1 - u.1) * (1 + 1 / (z.1 - u.1))) • entry false true u (column (insert z (insert x (B.erase u)))) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have b := zu u hu
      have c := xu u hu
      have d : u.1 - x.1 ≠ 0 := apart fun e => h (e ▸ hu)
      rw [Finset.erase_insert_of_ne (show x ≠ u from fun e => h (e ▸ hu)), weight_old h hu, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    rw [column_insert h, lower_last zx, ih zB, ih h, map_add, map_add, map_smul, map_smul, last_upper zx.symm, last_upper zx, map_sum, map_sum, ← column_insert h, ← column_insert zB]
    simp only [map_smul]
    rw [s1, s2, Finset.sum_insert h, Finset.erase_insert h, ratio_insert h, weight_new h, s3]
    match_scalars <;> field_simp <;> ring

/-- What a letter `T^{11}` taken away from a column leaves as a factor. -/
noncomputable def fade (B : Finset Right) (y : Right) : ℂ := ∏ k ∈ B, (y.1 + k.1) / (y.1 + k.1 + 1)

/-- What a letter `T^{22}` taken away from a column leaves as a factor. -/
noncomputable def swell (B : Finset Right) (y : Right) : ℂ := ∏ k ∈ B, (y.1 + k.1) / (y.1 + k.1 - 1)

omit [DecidableEq Right] in
theorem square (y z : Right) : (y.1 + z.1) ^ 2 - 1 = (y.1 + z.1 - 1) * (y.1 + z.1 + 1) := by ring

theorem lower_first (B : Finset Right) (y : Right) : lower false false y (column B) = fade B y • column B ∧ lower true false y (column B) = 0 ∧ lower true true y (column B) = swell B y • column B := by
  induction B using Finset.induction_on with
  | empty => simp [lower_vac, fade, swell]
  | insert z B h ih =>
    obtain ⟨a, b, c⟩ := ih
    have n1 := sum_ne' y z
    have n2 := dist_ne y z
    have f : fade (insert z B) y = (y.1 + z.1) / (y.1 + z.1 + 1) * fade B y := Finset.prod_insert h
    have g : swell (insert z B) y = (y.1 + z.1) / (y.1 + z.1 - 1) * swell B y := Finset.prod_insert h
    rw [column_insert h]
    refine ⟨?_, ?_, ?_⟩
    · rw [exchange, a, b, f, square]
      simp only [map_smul, map_zero, reduceCtorEq, if_false]
      match_scalars
      field_simp
    · rw [exchange, b]
      simp
    · rw [exchange, g, square]
      simp only [Fintype.sum_bool, b, c, map_smul, map_zero, if_true]
      match_scalars
      field_simp
      ring

/-- **What is left of a column when a letter `T^{12}` is taken away.** -/
theorem lower_upper (B : Finset Right) (y : Right) : lower false true y (column B) = fade B y • ∑ u ∈ B, (2 * weight B u / (y.1 + u.1 - 1)) • entry false true u (column (B.erase u)) := by
  induction B using Finset.induction_on with
  | empty => simp [lower_vac]
  | insert z B h ih =>
    obtain ⟨a, b, c⟩ := lower_first B y
    have n0 := sum_ne y z
    have n1 := sum_ne' y z
    have n2 := dist_ne y z
    have f : fade (insert z B) y = (y.1 + z.1) / (y.1 + z.1 + 1) * fade B y := Finset.prod_insert h
    have zu : ∀ u ∈ B, z.1 - u.1 ≠ 0 := fun u hu => apart fun e => h (e ▸ hu)
    have yu : ∀ u ∈ B, 1 - y.1 - u.1 ≠ 0 := fun u _ e => sum_ne' y u (by linear_combination -e)
    have K : ∑ u ∈ B, 2 * weight B u / ((y.1 + u.1 - 1) * (z.1 - u.1)) = (ratio B (1 - y.1) - ratio B z.1) / (y.1 + z.1 - 1) := by
      rw [eq_div_iff n1, ← poles_two B zu yu, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have a := zu u hu
      have b := yu u hu
      have c := sum_ne' y u
      rw [show y.1 + u.1 - 1 = -(1 - y.1 - u.1) by ring]
      field_simp
      ring
    have m : swell B y = fade B y * ratio B (1 - y.1) := by
      rw [swell, fade, ratio, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      have a := yu u hu
      have b := sum_ne' y u
      have c := dist_ne y u
      rw [show 1 - y.1 - u.1 - 2 = -(y.1 + u.1 + 1) by ring, show 1 - y.1 - u.1 = -(y.1 + u.1 - 1) by ring]
      field_simp
    have one : ∀ u ∈ B, entry true true z (entry false true u (column (B.erase u))) = (1 + 1 / (z.1 - u.1)) • entry false true u (column (insert z (B.erase u))) - (1 / (z.1 - u.1)) • entry false true z (column B) := fun u hu => by
      rw [last_upper (show z ≠ u from fun e => h (e ▸ hu)), ← column_insert fun m => h (Finset.mem_of_mem_erase m), column_erase hu]
    have s1 : ∑ u ∈ B, (2 * weight B u / (y.1 + u.1 - 1)) • entry true true z (entry false true u (column (B.erase u))) =
        ∑ u ∈ B, (2 * weight B u / (y.1 + u.1 - 1) * (1 + 1 / (z.1 - u.1))) • entry false true u (column (insert z (B.erase u))) - ((ratio B (1 - y.1) - ratio B z.1) / (y.1 + z.1 - 1)) • entry false true z (column B) := by
      rw [← K, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have a := zu u hu
      have b := sum_ne' y u
      rw [one u hu]
      match_scalars <;> field_simp
    have s3 : ((y.1 + z.1) / (y.1 + z.1 + 1)) • ∑ u ∈ B, (2 * weight (insert z B) u / (y.1 + u.1 - 1)) • entry false true u (column ((insert z B).erase u)) =
        ∑ u ∈ B, (2 * weight B u / (y.1 + u.1 - 1) * (1 + 1 / (z.1 - u.1))) • entry false true u (column (insert z (B.erase u))) + (1 / (y.1 + z.1 + 1)) • ∑ u ∈ B, (2 * weight B u / (z.1 - u.1)) • entry false true u (column (insert z (B.erase u))) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have b := zu u hu
      have c := sum_ne' y u
      have d : u.1 - z.1 ≠ 0 := apart fun e => h (e ▸ hu)
      rw [Finset.erase_insert_of_ne (show z ≠ u from fun e => h (e ▸ hu)), weight_old h hu, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    have s4 : ((y.1 + z.1) / (y.1 + z.1 + 1) * fade B y) • ∑ u ∈ B, (2 * weight (insert z B) u / (y.1 + u.1 - 1)) • entry false true u (column ((insert z B).erase u)) =
        fade B y • (∑ u ∈ B, (2 * weight B u / (y.1 + u.1 - 1) * (1 + 1 / (z.1 - u.1))) • entry false true u (column (insert z (B.erase u))) + (1 / (y.1 + z.1 + 1)) • ∑ u ∈ B, (2 * weight B u / (z.1 - u.1)) • entry false true u (column (insert z (B.erase u)))) := by
      rw [mul_comm, mul_smul, s3]
    rw [column_insert h, exchange, square]
    simp only [Fintype.sum_bool, if_true, ih, a, b, c, map_smul, map_zero, map_sum]
    rw [off_column B h, s1, m, Finset.sum_insert h, Finset.erase_insert h, weight_new h, f, smul_add ((y.1 + z.1) / (y.1 + z.1 + 1) * fade B y), s4]
    match_scalars <;> field_simp
    ring

#print axioms apart'
#print axioms last_comm
#print axioms last_upper
#print axioms lower_last
#print axioms column_empty
#print axioms column_insert
#print axioms column_erase
#print axioms off_column
#print axioms square
#print axioms lower_first
#print axioms lower_upper
end Column
