import Fused
import Poles

/- Words made of pairs. A pair is a letter across at `z` and one across at `z - 1`. One pair for each point of a finite set makes a pile, and the letters act on piles by the same fractions as on columns. -/
namespace Pile
open Weave Fused Poles

/-- The point itself, among the wider ones. -/
def near (z : Right) : Wide := ⟨z.1, by linarith [z.2]⟩

/-- The point one step nearer. -/
def under (z : Right) : Wide := ⟨z.1 - 1, by rw [Complex.sub_re, Complex.one_re]; linarith [z.2]⟩

/-- Letters across can be exchanged. -/
theorem across_comm (z x : Wide) (q : Wave) : add true z (add true x q) = add true x (add true z q) := by
  have a := order z x true true q
  have b := order x z true true q
  have e : (2 : ℂ) • add true z (add true x q) = (2 : ℂ) • add true x (add true z q) := by linear_combination (norm := module) a - b
  exact smul_right_injective _ two_ne_zero e

/-- A letter along goes past a letter across. -/
theorem along_across {v x : Wide} (ne : v.1 - x.1 ≠ 0) (q : Wave) : add false v (add true x q) = (1 - 1 / (v.1 - x.1)) • add true x (add false v q) + (1 / (v.1 - x.1)) • add true v (add false x q) := by
  have a := order v x false true q
  have b := order x v false true q
  have k : ((v.1 - x.1) ^ 2) • add false v (add true x q) = ((v.1 - x.1) ^ 2 - (v.1 - x.1)) • add true x (add false v q) + (v.1 - x.1) • add true v (add false x q) := by
    linear_combination (norm := module) (v.1 - x.1 - 1) • a - b
  have : add false v (add true x q) = (1 / (v.1 - x.1) ^ 2) • (((v.1 - x.1) ^ 2) • add false v (add true x q)) := by rw [smul_smul, one_div_mul_cancel (pow_ne_zero 2 ne), one_smul]
  rw [this, k]
  match_scalars <;> field_simp

/-- A pair across. -/
noncomputable def twin (z : Right) (q : Wave) : Wave := add true (near z) (add true (under z) q)

/-- A pair with one letter along. -/
noncomputable def half (z : Right) (q : Wave) : Wave := add true (near z) (add false (under z) q)

theorem half_eq (z : Right) (q : Wave) : add false (near z) (add true (under z) q) = half z q := by
  have a := order (near z) (under z) true false q
  have b := order (near z) (under z) false true q
  have k : (near z).1 - (under z).1 = 1 := by simp [near, under]
  rw [k] at a b
  have e : (2 : ℂ) • add false (near z) (add true (under z) q) = (2 : ℂ) • half z q := by
    rw [half]
    linear_combination (norm := module) b - a
  exact smul_right_injective _ two_ne_zero e

theorem twin_add (z x : Right) (q : Wave) : twin x (add true (near z) q) = add true (near z) (twin x q) := by
  rw [twin, across_comm (under x), across_comm (near x), twin]

theorem twin_smul (z : Right) (k : ℂ) (q : Wave) : twin z (k • q) = k • twin z q := by simp only [twin, map_smul]

theorem twin_plus (z : Right) (q r : Wave) : twin z (q + r) = twin z q + twin z r := by simp only [twin, map_add]

theorem twin_sum {κ : Type*} (z : Right) (s : Finset κ) (f : κ → Wave) : twin z (∑ i ∈ s, f i) = ∑ i ∈ s, twin z (f i) := by simp only [twin, map_sum]

theorem twin_comm (z x : Right) (q : Wave) : twin z (twin x q) = twin x (twin z q) := by
  rw [twin, twin, across_comm (under z), across_comm (under z), across_comm (near z) (near x), across_comm (near z) (under x)]
  rfl

/-- A letter along goes past a pair. -/
theorem along_twin {v : Wide} {x : Right} (n0 : v.1 - x.1 ≠ 0) (n1 : v.1 - x.1 + 1 ≠ 0) (q : Wave) : add false v (twin x q) = ((v.1 - x.1 - 1) / (v.1 - x.1 + 1)) • twin x (add false v q) + (2 / (v.1 - x.1 + 1)) • add true v (half x q) := by
  have a : v.1 - (near x).1 ≠ 0 := n0
  have e : v.1 - (under x).1 = v.1 - x.1 + 1 := by simp only [under]; ring
  have b : v.1 - (under x).1 ≠ 0 := by rwa [e]
  rw [twin, along_across a, along_across b, half_eq, map_add, map_smul, map_smul, across_comm (near x) v, e]
  have : (near x).1 = x.1 := rfl
  rw [this, ← half, ← twin]
  match_scalars <;> field_simp <;> ring

/-- A mixed pair goes past a pair. -/
theorem half_twin {z x : Right} (n0 : z.1 - x.1 ≠ 0) (n1 : z.1 - x.1 - 1 ≠ 0) (q : Wave) : half z (twin x q) = ((z.1 - x.1 - 2) / (z.1 - x.1)) • twin x (half z q) + (2 / (z.1 - x.1)) • twin z (half x q) := by
  have e : (under z).1 - x.1 = z.1 - x.1 - 1 := by simp only [under]; ring
  have e' : (under z).1 - x.1 + 1 = z.1 - x.1 := by rw [e]; ring
  rw [half, along_twin (by rwa [e]) (by rwa [e']), e', e, map_add, map_smul, map_smul, ← twin_add, ← half, ← twin]
  congr 3
  ring

/-- Taking a letter along away from a pair. -/
theorem drop_along (y z : Right) (q : Wave) : drop false (near y) (twin z q) = ((y.1 + z.1 - 1) / (y.1 + z.1 + 1)) • twin z (drop false (near y) q) := by
  have n0 := sum_ne y z
  have n2 : y.1 + z.1 + 1 ≠ 0 := wide_ne (near y) (near z)
  have a : (near y).1 + (near z).1 + 1 = y.1 + z.1 + 1 := rfl
  have b : (near y).1 + (under z).1 + 1 = y.1 + z.1 := by simp only [near, under]; ring
  rw [twin, drop_add, drop_add, a, b]
  simp only [reduceCtorEq, if_false, map_smul, twin]
  match_scalars
  field_simp
  ring

/-- Taking a letter across away from a pair. -/
theorem drop_across (y z : Right) (q : Wave) : drop true (near y) (twin z q) = twin z (drop true (near y) q) + (2 / (y.1 + z.1 + 1)) • half z (drop false (near y) q) := by
  have n0 := sum_ne y z
  have n2 : y.1 + z.1 + 1 ≠ 0 := wide_ne (near y) (near z)
  have a : (near y).1 + (near z).1 + 1 = y.1 + z.1 + 1 := rfl
  have b : (near y).1 + (under z).1 + 1 = y.1 + z.1 := by simp only [near, under]; ring
  rw [twin, drop_add, drop_add]
  simp only [if_true, Bool.not_true]
  rw [drop_add, a, b]
  simp only [reduceCtorEq, if_false, map_smul, map_add, half_eq, twin, half]
  match_scalars <;> field_simp
  ring

/-- One pair for each point. -/
noncomputable def pile (S : Finset Right) : Wave := S.toList.foldr twin still

@[simp] theorem pile_empty : pile ∅ = still := by simp [pile]

variable [DecidableEq Right]

theorem pile_insert {S : Finset Right} {z : Right} (h : z ∉ S) : pile (insert z S) = twin z (pile S) := by
  haveI : LeftCommutative twin := ⟨twin_comm⟩
  rw [pile, (Finset.toList_insert h).foldr_eq, List.foldr_cons, pile]

/-- Points at pairwise different heights. -/
def Tidy (S : Finset Right) : Prop := ∀ u ∈ S, ∀ k ∈ S, u ≠ k → u.1.im ≠ k.1.im

omit [DecidableEq Right] in
theorem off {u k : Right} (h : u.1.im ≠ k.1.im) (r : ℝ) : u.1 - k.1 + r ≠ 0 := fun e => h (by
  have := congrArg Complex.im e
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.zero_im, add_zero] at this
  linarith)

omit [DecidableEq Right] in
theorem offs {u k : Right} (h : u.1.im ≠ k.1.im) : u.1 - k.1 ≠ 0 ∧ u.1 - k.1 - 1 ≠ 0 ∧ u.1 - k.1 + 1 ≠ 0 ∧ u.1 - k.1 + 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using off h 0
  · simpa [sub_eq_add_neg] using off h (-1)
  · simpa using off h 1
  · simpa using off h 2

theorem Tidy.of_insert {S : Finset Right} {x : Right} (h : Tidy (insert x S)) : Tidy S := fun u hu k hk => h u (Finset.mem_insert_of_mem hu) k (Finset.mem_insert_of_mem hk)

/-- **A mixed pair in front of a pile.** -/
theorem half_pile (S : Finset Right) : ∀ {z : Right}, z ∉ S → Tidy (insert z S) → half z (pile S) = ratio S z.1 • add true (near z) (pile S) + ∑ u ∈ S, (2 * weight S u / (z.1 - u.1)) • add true (near u) (pile (insert z (S.erase u))) := by
  induction S using Finset.induction_on with
  | empty => intro z _ _; simp [ratio, half, along_still]
  | insert x S h ih =>
    intro z hz tidy
    have zx : z ≠ x := fun e => hz (e ▸ Finset.mem_insert_self _ _)
    have zS : z ∉ S := fun m => hz (Finset.mem_insert_of_mem m)
    have tz : Tidy (insert z S) := fun u hu k hk => tidy u (Finset.insert_subset_insert z (Finset.subset_insert x S) hu) k (Finset.insert_subset_insert z (Finset.subset_insert x S) hk)
    obtain ⟨a, b, -, -⟩ := offs (tidy z (Finset.mem_insert_self _ _) x (by simp) zx)
    have zu : ∀ u ∈ S, z.1 - u.1 ≠ 0 := fun u hu => apart fun e => zS (e ▸ hu)
    have xu : ∀ u ∈ S, x.1 - u.1 ≠ 0 := fun u hu => apart fun e => h (e ▸ hu)
    have s1 : twin x (∑ u ∈ S, (2 * weight S u / (z.1 - u.1)) • add true (near u) (pile (insert z (S.erase u)))) = ∑ u ∈ S, (2 * weight S u / (z.1 - u.1)) • add true (near u) (pile (insert z (insert x (S.erase u)))) := by
      rw [twin_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [twin_smul, twin_add, ← pile_insert, Finset.insert_comm]
      exact fun m => (Finset.mem_insert.mp m).elim (fun e => zx e.symm) fun m => h (Finset.mem_of_mem_erase m)
    have s2 : twin z (∑ u ∈ S, (2 * weight S u / (x.1 - u.1)) • add true (near u) (pile (insert x (S.erase u)))) = ∑ u ∈ S, (2 * weight S u / (x.1 - u.1)) • add true (near u) (pile (insert z (insert x (S.erase u)))) := by
      rw [twin_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [twin_smul, twin_add, ← pile_insert]
      exact fun m => (Finset.mem_insert.mp m).elim zx fun m => zS (Finset.mem_of_mem_erase m)
    have s3 : ∑ u ∈ S, (2 * weight (insert x S) u / (z.1 - u.1)) • add true (near u) (pile (insert z ((insert x S).erase u))) =
        ((z.1 - x.1 - 2) / (z.1 - x.1)) • ∑ u ∈ S, (2 * weight S u / (z.1 - u.1)) • add true (near u) (pile (insert z (insert x (S.erase u)))) +
        (2 / (z.1 - x.1)) • ∑ u ∈ S, (2 * weight S u / (x.1 - u.1)) • add true (near u) (pile (insert z (insert x (S.erase u)))) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have b := zu u hu
      have c := xu u hu
      have d : u.1 - x.1 ≠ 0 := apart fun e => h (e ▸ hu)
      rw [Finset.erase_insert_of_ne (show x ≠ u from fun e => h (e ▸ hu)), weight_old h hu, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    rw [pile_insert h, half_twin a b, ih zS tz, ih h tidy.of_insert, twin_plus, twin_plus, twin_smul, twin_smul, twin_add, twin_add, s1, s2, ← pile_insert h, ← pile_insert zS, Finset.sum_insert h, Finset.erase_insert h, ratio_insert h, weight_new h, s3]
    match_scalars <;> field_simp

/-- What a letter along taken away from a pile leaves as a factor. -/
noncomputable def thin (S : Finset Right) (y : Right) : ℂ := ∏ k ∈ S, (y.1 + k.1 - 1) / (y.1 + k.1 + 1)

theorem drop_first (S : Finset Right) (y : Right) : drop false (near y) (pile S) = thin S y • pile S := by
  induction S using Finset.induction_on with
  | empty => simp [thin, drop_still]
  | insert z S h ih =>
    rw [pile_insert h, drop_along, ih, twin_smul, smul_smul, thin, thin, Finset.prod_insert h]

/-- **What is left of a pile when a letter across is taken away.** -/
theorem drop_second (S : Finset Right) (tidy : Tidy S) (y : Right) : drop true (near y) (pile S) = ∑ u ∈ S, (2 * weight S u * thin S y / (y.1 + u.1 - 1)) • add true (near u) (pile (S.erase u)) := by
  induction S using Finset.induction_on with
  | empty => simp [drop_still]
  | insert z S h ih =>
    have n1 := sum_ne' y z
    have n2 : y.1 + z.1 + 1 ≠ 0 := wide_ne (near y) (near z)
    have zu : ∀ u ∈ S, z.1 - u.1 ≠ 0 := fun u hu => apart fun e => h (e ▸ hu)
    have t : thin (insert z S) y = (y.1 + z.1 - 1) / (y.1 + z.1 + 1) * thin S y := Finset.prod_insert h
    have s1 : twin z (∑ u ∈ S, (2 * weight S u * thin S y / (y.1 + u.1 - 1)) • add true (near u) (pile (S.erase u))) = ∑ u ∈ S, (2 * weight S u * thin S y / (y.1 + u.1 - 1)) • add true (near u) (pile (insert z (S.erase u))) := by
      rw [twin_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [twin_smul, twin_add, ← pile_insert fun m => h (Finset.mem_of_mem_erase m)]
    have s3 : ∑ u ∈ S, (2 * weight (insert z S) u * ((y.1 + z.1 - 1) / (y.1 + z.1 + 1) * thin S y) / (y.1 + u.1 - 1)) • add true (near u) (pile ((insert z S).erase u)) =
        ∑ u ∈ S, (2 * weight S u * thin S y / (y.1 + u.1 - 1)) • add true (near u) (pile (insert z (S.erase u))) + (2 / (y.1 + z.1 + 1) * thin S y) • ∑ u ∈ S, (2 * weight S u / (z.1 - u.1)) • add true (near u) (pile (insert z (S.erase u))) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have b := zu u hu
      have c := sum_ne' y u
      have d : u.1 - z.1 ≠ 0 := apart fun e => h (e ▸ hu)
      rw [Finset.erase_insert_of_ne (show z ≠ u from fun e => h (e ▸ hu)), weight_old h hu, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    rw [pile_insert h, drop_across, ih tidy.of_insert, s1, drop_first, half, map_smul, map_smul, ← half, half_pile S h tidy, Finset.sum_insert h, Finset.erase_insert h, weight_new h, t, s3]
    match_scalars <;> field_simp

/-- What a letter along in front of a pile leaves as a factor. -/
noncomputable def pass (S : Finset Right) (v : ℂ) : ℂ := ∏ k ∈ S, (v - k.1 - 1) / (v - k.1 + 1)

/-- **A letter along in front of a pile.** -/
theorem along_pile (S : Finset Right) (tidy : Tidy S) {v : Wide} (hv : ∀ u ∈ S, v.1 - u.1 ≠ 0 ∧ v.1 - u.1 + 1 ≠ 0) : add false v (pile S) = pass S v.1 • pile S + ∑ u ∈ S, (2 * weight S u / (v.1 - u.1 + 1)) • add true v (add true (near u) (pile (S.erase u))) := by
  induction S using Finset.induction_on with
  | empty => simp [pass, along_still]
  | insert x S h ih =>
    obtain ⟨a, b⟩ := hv x (Finset.mem_insert_self _ _)
    have xu : ∀ u ∈ S, x.1 - u.1 ≠ 0 := fun u hu => apart fun e => h (e ▸ hu)
    have t : pass (insert x S) v.1 = (v.1 - x.1 - 1) / (v.1 - x.1 + 1) * pass S v.1 := Finset.prod_insert h
    have s1 : twin x (∑ u ∈ S, (2 * weight S u / (v.1 - u.1 + 1)) • add true v (add true (near u) (pile (S.erase u)))) = ∑ u ∈ S, (2 * weight S u / (v.1 - u.1 + 1)) • add true v (add true (near u) (pile (insert x (S.erase u)))) := by
      rw [twin_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [twin_smul, twin, across_comm (under x), across_comm (near x), ← twin, twin_add, ← pile_insert fun m => h (Finset.mem_of_mem_erase m)]
    have s3 : ∑ u ∈ S, (2 * weight (insert x S) u / (v.1 - u.1 + 1)) • add true v (add true (near u) (pile ((insert x S).erase u))) =
        ((v.1 - x.1 - 1) / (v.1 - x.1 + 1)) • ∑ u ∈ S, (2 * weight S u / (v.1 - u.1 + 1)) • add true v (add true (near u) (pile (insert x (S.erase u)))) +
        (2 / (v.1 - x.1 + 1)) • add true v (∑ u ∈ S, (2 * weight S u / (x.1 - u.1)) • add true (near u) (pile (insert x (S.erase u)))) := by
      rw [map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have c := xu u hu
      have c' := (hv u (Finset.mem_insert_of_mem hu)).2
      have d : u.1 - x.1 ≠ 0 := apart fun e => h (e ▸ hu)
      rw [Finset.erase_insert_of_ne (show x ≠ u from fun e => h (e ▸ hu)), weight_old h hu, map_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    rw [pile_insert h, along_twin a b, ih tidy.of_insert fun u hu => hv u (Finset.mem_insert_of_mem hu), twin_plus, twin_smul, s1, half_pile S h tidy, map_add, map_smul, ← pile_insert h, Finset.sum_insert h, Finset.erase_insert h, weight_new h, t, s3]
    match_scalars <;> field_simp

#print axioms across_comm
#print axioms along_across
#print axioms half_eq
#print axioms twin_add
#print axioms twin_smul
#print axioms twin_plus
#print axioms twin_sum
#print axioms twin_comm
#print axioms along_twin
#print axioms half_twin
#print axioms drop_along
#print axioms drop_across
#print axioms pile_empty
#print axioms pile_insert
#print axioms off
#print axioms offs
#print axioms Tidy.of_insert
#print axioms half_pile
#print axioms drop_first
#print axioms drop_second
#print axioms along_pile
end Pile
