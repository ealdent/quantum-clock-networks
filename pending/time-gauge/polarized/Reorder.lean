import Entries

/- The order of the letters. Two letters can be exchanged, at the price of terms in which they have swapped a direction. The difference of the two sides overlaps with nothing. -/
namespace Reorder
open Swaps Weave Entries

/-- Three directions: of the letter taken away, of the first and of the second letter. -/
abbrev Triple := Bool × Bool × Bool

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- A letter goes past the first letter, seen by the first directions. -/
def firstA (s : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => (s - 1) • F i j + F (i.2.1, i.1, i.2.2) j

/-- A letter goes past the second letter, seen by the first directions. -/
def firstB (s : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => (s - 1) • F i j + F (i.2.2, i.2.1, i.1) j

/-- A letter goes past the first letter, seen by the second directions. -/
def secondA (s : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => s • F i j + if j.1 = j.2.1 then ∑ m, F i (m, m, j.2.2) else 0

/-- A letter goes past the second letter, seen by the second directions. -/
def secondB (s : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => s • F i j + if j.1 = j.2.2 then ∑ m, F i (m, j.2.1, m) else 0

/-- The two letters swap their first directions. -/
def swapFirst (k : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => k • F i j + F (i.1, i.2.2, i.2.1) j

/-- The two letters swap their second directions. -/
def swapSecond (k : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => k • F i j + F i (j.1, j.2.2, j.2.1)

theorem first_braid (s t : ℂ) (F : Triple → Triple → E) : swapFirst (s - t) (firstA s (firstB t F)) = firstB t (firstA s (swapFirst (s - t) F)) := by
  funext i j
  simp only [swapFirst, firstA, firstB]
  module

theorem second_braid (s t : ℂ) (F : Triple → Triple → E) : swapSecond (s - t) (secondB t (secondA s F)) = secondA s (secondB t (swapSecond (s - t) F)) := by
  funext i ⟨f, b, d⟩
  cases f <;> cases b <;> cases d <;> simp [swapSecond, secondA, secondB] <;> module

theorem AA (s t : ℂ) (F : Triple → Triple → E) : firstA s (secondA t F) = secondA t (firstA s F) := by
  funext i j
  simp only [firstA, secondA, Fintype.sum_bool]
  split_ifs <;> module

theorem AB (s t : ℂ) (F : Triple → Triple → E) : firstA s (secondB t F) = secondB t (firstA s F) := by
  funext i j
  simp only [firstA, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem BA (s t : ℂ) (F : Triple → Triple → E) : firstB s (secondA t F) = secondA t (firstB s F) := by
  funext i j
  simp only [firstB, secondA, Fintype.sum_bool]
  split_ifs <;> module

theorem BB (s t : ℂ) (F : Triple → Triple → E) : firstB s (secondB t F) = secondB t (firstB s F) := by
  funext i j
  simp only [firstB, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem swap_A (k t : ℂ) (F : Triple → Triple → E) : swapFirst k (secondA t F) = secondA t (swapFirst k F) := by
  funext i j
  simp only [swapFirst, secondA, Fintype.sum_bool]
  split_ifs <;> module

theorem swap_B (k t : ℂ) (F : Triple → Triple → E) : swapFirst k (secondB t F) = secondB t (swapFirst k F) := by
  funext i j
  simp only [swapFirst, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem A_swap (k t : ℂ) (F : Triple → Triple → E) : swapSecond k (firstA t F) = firstA t (swapSecond k F) := by
  funext i j
  simp only [swapSecond, firstA]
  module

theorem B_swap (k t : ℂ) (F : Triple → Triple → E) : swapSecond k (firstB t F) = firstB t (swapSecond k F) := by
  funext i j
  simp only [swapSecond, firstB]
  module

/-- A letter goes past two letters, in both orders. The differences of the two orders go over into such differences. -/
theorem braid (s t : ℂ) (W V : Triple → Triple → E) : (fun i j => swapFirst (s - t) (firstA s (secondA s (firstB t (secondB t W)))) i j - swapSecond (s - t) (firstB t (secondB t (firstA s (secondA s V)))) i j) =
    firstB t (firstA s (secondA s (secondB t fun i j => swapFirst (s - t) W i j - swapSecond (s - t) V i j))) := by
  have a : swapFirst (s - t) (firstA s (secondA s (firstB t (secondB t W)))) = firstB t (firstA s (secondA s (secondB t (swapFirst (s - t) W)))) := by
    rw [← BA, ← swap_B, ← swap_A, ← first_braid]
  have b : swapSecond (s - t) (firstB t (secondB t (firstA s (secondA s V)))) = firstB t (firstA s (secondA s (secondB t (swapSecond (s - t) V)))) := by
    rw [← AB, B_swap, A_swap, second_braid]
  rw [a, b]
  funext i j
  simp only [firstA, firstB, secondA, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem scale_A (k s : ℂ) (F : Triple → Triple → E) : firstA s (secondA s fun i j => k • F i j) = fun i j => k • firstA s (secondA s F) i j := by
  funext i j
  simp only [firstA, secondA, Fintype.sum_bool]
  split_ifs <;> module

theorem scale_B (k s : ℂ) (F : Triple → Triple → E) : firstB s (secondB s fun i j => k • F i j) = fun i j => k • firstB s (secondB s F) i j := by
  funext i j
  simp only [firstB, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem wipe_one (y : ℂ) (z : Right) (s : Bool → Bool → Acts) (i j : Triple) : wipe i.1 j.1 y (put ((z, i.2.1), j.2.1) (s i.2.2 j.2.2)) =
    ((y + z.1) ^ 2 - 1)⁻¹ • firstA (y + z.1) (secondA (y + z.1) fun i j => put ((z, i.2.1), j.2.1) (wipe i.1 j.1 y (s i.2.2 j.2.2))) i j := by
  rw [wipe_put]
  simp only [firstA, secondA, Fintype.sum_bool]
  split_ifs <;> module

theorem wipe_two (y : ℂ) (x : Right) (s : Bool → Bool → Acts) (i j : Triple) : wipe i.1 j.1 y (put ((x, i.2.2), j.2.2) (s i.2.1 j.2.1)) =
    ((y + x.1) ^ 2 - 1)⁻¹ • firstB (y + x.1) (secondB (y + x.1) fun i j => put ((x, i.2.2), j.2.2) (wipe i.1 j.1 y (s i.2.1 j.2.1))) i j := by
  rw [wipe_put]
  simp only [firstB, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem put_two (y : ℂ) (z x : Right) (s : Acts) (i j : Triple) : put ((z, i.2.1), j.2.1) (wipe i.1 j.1 y (put ((x, i.2.2), j.2.2) s)) =
    ((y + x.1) ^ 2 - 1)⁻¹ • firstB (y + x.1) (secondB (y + x.1) fun i j => put ((z, i.2.1), j.2.1) (put ((x, i.2.2), j.2.2) (wipe i.1 j.1 y s))) i j := by
  rw [wipe_put]
  simp only [firstB, secondB, Fintype.sum_bool]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> module

theorem put_one (y : ℂ) (z x : Right) (s : Acts) (i j : Triple) : put ((x, i.2.2), j.2.2) (wipe i.1 j.1 y (put ((z, i.2.1), j.2.1) s)) =
    ((y + z.1) ^ 2 - 1)⁻¹ • firstA (y + z.1) (secondA (y + z.1) fun i j => put ((x, i.2.2), j.2.2) (put ((z, i.2.1), j.2.1) (wipe i.1 j.1 y s))) i j := by
  rw [wipe_put]
  simp only [firstA, secondA, Fintype.sum_bool]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> module

/-- The difference of two orders of two letters. -/
noncomputable def differ (z x : Right) (a b c d : Bool) (s : Acts) : Acts :=
  (z.1 - x.1) • put ((z, a), b) (put ((x, c), d) s) + put ((z, c), b) (put ((x, a), d) s) - ((z.1 - x.1) • put ((x, c), d) (put ((z, a), b) s) + put ((x, c), b) (put ((z, a), d) s))

theorem wipe_differ (y : ℂ) (z x : Right) (s : Acts) (i j : Triple) : wipe i.1 j.1 y (differ z x i.2.1 j.2.1 i.2.2 j.2.2 s) =
    (((y + z.1) ^ 2 - 1)⁻¹ * ((y + x.1) ^ 2 - 1)⁻¹) • firstB (y + x.1) (firstA (y + z.1) (secondA (y + z.1) (secondB (y + x.1) fun i j => differ z x i.2.1 j.2.1 i.2.2 j.2.2 (wipe i.1 j.1 y s)))) i j := by
  have w : ∀ i j : Triple, wipe i.1 j.1 y (put ((z, i.2.1), j.2.1) (put ((x, i.2.2), j.2.2) s)) = (((y + z.1) ^ 2 - 1)⁻¹ * ((y + x.1) ^ 2 - 1)⁻¹) •
      firstA (y + z.1) (secondA (y + z.1) (firstB (y + x.1) (secondB (y + x.1) fun i j => put ((z, i.2.1), j.2.1) (put ((x, i.2.2), j.2.2) (wipe i.1 j.1 y s))))) i j := fun i j => by
    rw [wipe_one y z fun c d => put ((x, c), d) s]
    simp only [put_two, scale_A, smul_smul]
  have v : ∀ i j : Triple, wipe i.1 j.1 y (put ((x, i.2.2), j.2.2) (put ((z, i.2.1), j.2.1) s)) = (((y + z.1) ^ 2 - 1)⁻¹ * ((y + x.1) ^ 2 - 1)⁻¹) •
      firstB (y + x.1) (secondB (y + x.1) (firstA (y + z.1) (secondA (y + z.1) fun i j => put ((x, i.2.2), j.2.2) (put ((z, i.2.1), j.2.1) (wipe i.1 j.1 y s))))) i j := fun i j => by
    rw [wipe_two y x fun c d => put ((z, c), d) s]
    simp only [put_one, scale_B, smul_smul]
    rw [mul_comm]
  have k := congrFun (congrFun (braid (y + z.1) (y + x.1) (fun i j => put ((z, i.2.1), j.2.1) (put ((x, i.2.2), j.2.2) (wipe i.1 j.1 y s))) fun i j => put ((x, i.2.2), j.2.2) (put ((z, i.2.1), j.2.1) (wipe i.1 j.1 y s))) i) j
  have e : y + z.1 - (y + x.1) = z.1 - x.1 := by ring
  rw [e] at k
  have d : (fun i j : Triple => swapFirst (z.1 - x.1) (fun i j => put ((z, i.2.1), j.2.1) (put ((x, i.2.2), j.2.2) (wipe i.1 j.1 y s))) i j - swapSecond (z.1 - x.1) (fun i j => put ((x, i.2.2), j.2.2) (put ((z, i.2.1), j.2.1) (wipe i.1 j.1 y s))) i j) =
      fun i j => differ z x i.2.1 j.2.1 i.2.2 j.2.2 (wipe i.1 j.1 y s) := rfl
  rw [d] at k
  rw [← k, differ, map_sub, map_add, map_add, map_smul, map_smul, w i j, w (i.1, i.2.2, i.2.1) j, v i j, v i (j.1, j.2.2, j.2.1)]
  simp only [swapFirst, swapSecond]
  module

/-- All combinations of differences of orders. -/
noncomputable def differences (z x : Right) : Submodule ℂ Acts := Submodule.span ℂ {u | ∃ a b c d s, u = differ z x a b c d s}

/-- **The two orders of two letters differ by nothing that can be seen.** -/
theorem differ_void (z x : Right) (a b c d : Bool) (s : Acts) : Void (differ z x a b c d s) := by
  refine void_of (differences z x) (fun u hu => ?_) (fun u hu e f y => ?_) (Submodule.subset_span ⟨a, b, c, d, s, rfl⟩)
  · induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨a, b, c, d, s, rfl⟩ := h
      simp only [differ, map_sub, map_add, map_smul, close_put]
      cases a <;> cases b <;> cases c <;> cases d <;> simp
    | zero => simp
    | add u u' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul k u _ h => rw [map_smul, h, smul_zero]
  · induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨a, b, c, d, s, rfl⟩ := h
      rw [wipe_differ y.1 z x s (e, a, c) (f, b, d)]
      refine Submodule.smul_mem _ _ ?_
      have base : ∀ i j : Triple, differ z x i.2.1 j.2.1 i.2.2 j.2.2 (wipe i.1 j.1 y.1 s) ∈ differences z x := fun i j => Submodule.subset_span ⟨_, _, _, _, _, rfl⟩
      have fA : ∀ (k : ℂ) (F : Triple → Triple → Acts), (∀ i j, F i j ∈ differences z x) → ∀ i j, firstA k F i j ∈ differences z x := fun k F h i j => Submodule.add_mem _ (Submodule.smul_mem _ _ (h _ _)) (h _ _)
      have fB : ∀ (k : ℂ) (F : Triple → Triple → Acts), (∀ i j, F i j ∈ differences z x) → ∀ i j, firstB k F i j ∈ differences z x := fun k F h i j => Submodule.add_mem _ (Submodule.smul_mem _ _ (h _ _)) (h _ _)
      have sA : ∀ (k : ℂ) (F : Triple → Triple → Acts), (∀ i j, F i j ∈ differences z x) → ∀ i j, secondA k F i j ∈ differences z x := fun k F h i j => Submodule.add_mem _ (Submodule.smul_mem _ _ (h _ _)) (by
        split_ifs
        · exact Submodule.sum_mem _ fun m _ => h _ _
        · exact Submodule.zero_mem _)
      have sB : ∀ (k : ℂ) (F : Triple → Triple → Acts), (∀ i j, F i j ∈ differences z x) → ∀ i j, secondB k F i j ∈ differences z x := fun k F h i j => Submodule.add_mem _ (Submodule.smul_mem _ _ (h _ _)) (by
        split_ifs
        · exact Submodule.sum_mem _ fun m _ => h _ _
        · exact Submodule.zero_mem _)
      exact fB _ _ (fA _ _ (sA _ _ (sB _ _ base))) _ _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u u' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul k u _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

#print axioms first_braid
#print axioms second_braid
#print axioms AA
#print axioms AB
#print axioms BA
#print axioms BB
#print axioms swap_A
#print axioms swap_B
#print axioms A_swap
#print axioms B_swap
#print axioms braid
#print axioms scale_A
#print axioms scale_B
#print axioms wipe_one
#print axioms wipe_two
#print axioms put_two
#print axioms put_one
#print axioms wipe_differ
#print axioms differ_void
end Reorder
