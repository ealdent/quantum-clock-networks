import Reorder
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination

/- The words of the positive space, with those left out that overlap with nothing. Here too two letters can be exchanged at the price of swapped directions, and a letter along acts on the empty word like nothing. -/
namespace Fused
open Swaps Ledger Mirror Weave Reorder

/-- Words that overlap with nothing. -/
def nulls : Submodule ℂ (States Wide) where
  carrier := {x | ∀ t, pair Subtype.val t x = 0}
  add_mem' hx hy t := by rw [map_add, hx t, hy t, add_zero]
  zero_mem' t := map_zero _
  smul_mem' k x h t := by rw [map_smul, h t, smul_zero]

theorem null_take {x : States Wide} (h : x ∈ nulls) (b : Bool) (y : Wide) : take Subtype.val b y.1 x ∈ nulls := fun t => by rw [← pair_put]; exact h _

theorem null_put {x : States Wide} (h : x ∈ nulls) (l : Wide × Bool) : put l x ∈ nulls := fun t => by
  obtain ⟨z, b⟩ := l
  rw [pair_comm, pair_put, pair_comm]
  exact h _

/-- A family of words overlaps with nothing if its members leave nothing at the end, and taking a letter away leads to combinations of members. -/
theorem null_of (A : Submodule ℂ (States Wide)) (h : ∀ x ∈ A, clear x = 0) (k : ∀ x ∈ A, ∀ (b : Bool) (y : Wide), take Subtype.val b y.1 x ∈ A) {x : States Wide} (hx : x ∈ A) : x ∈ nulls := fun t => by
  induction t using every with
  | zero => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, add_zero]
  | mul a s hs => rw [map_smul, LinearMap.smul_apply, hs, smul_zero]
  | one w =>
    induction w generalizing x with
    | nil => exact (pair_bare Subtype.val x).trans (h x hx)
    | cons l u ih =>
      obtain ⟨y, b⟩ := l
      rw [← put_word, pair_put]
      exact ih (k x hx b y)

theorem wide_ne (y z : Wide) : y.1 + z.1 + 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
  linarith [y.2, z.2]

/-- Taking a letter away, in the form in which both directions enter in the same way. -/
theorem take_even (f b : Bool) (y z : Wide) (s : States Wide) : take Subtype.val f y.1 (put (z, b) s) = (y.1 + z.1 + 1)⁻¹ • ((y.1 + z.1) • put (z, b) (take Subtype.val f y.1 s) + if f = b then ∑ m, put (z, m) (take Subtype.val m y.1 s) else 0) := by
  have ne := wide_ne y z
  rw [take_put, Fintype.sum_bool]
  cases f <;> cases b <;> simp <;> match_scalars <;> field_simp <;> ring

/-- The difference of two orders of two letters. -/
noncomputable def change (z x : Wide) (b d : Bool) (s : States Wide) : States Wide :=
  (z.1 - x.1 + 1) • put (z, b) (put (x, d) s) - ((z.1 - x.1) • put (x, d) (put (z, b) s) + put (x, b) (put (z, d) s))

theorem even_A (k s : ℂ) (F : Triple → Triple → States Wide) : secondA s (fun i j => k • F i j) = fun i j => k • secondA s F i j := by
  funext i j
  simp only [secondA, Fintype.sum_bool]
  split_ifs <;> module

theorem even_B (k s : ℂ) (F : Triple → Triple → States Wide) : secondB s (fun i j => k • F i j) = fun i j => k • secondB s F i j := by
  funext i j
  simp only [secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem take_one (y z : Wide) (s : Bool → States Wide) (i j : Triple) : take Subtype.val j.1 y.1 (put (z, j.2.1) (s j.2.2)) =
    (y.1 + z.1 + 1)⁻¹ • secondA (y.1 + z.1) (fun _ j => put (z, j.2.1) (take Subtype.val j.1 y.1 (s j.2.2))) i j := by
  rw [take_even]
  rfl

theorem take_two (y x : Wide) (s : Bool → States Wide) (i j : Triple) : take Subtype.val j.1 y.1 (put (x, j.2.2) (s j.2.1)) =
    (y.1 + x.1 + 1)⁻¹ • secondB (y.1 + x.1) (fun _ j => put (x, j.2.2) (take Subtype.val j.1 y.1 (s j.2.1))) i j := by
  rw [take_even]
  rfl

theorem put_two (y z x : Wide) (s : States Wide) (i j : Triple) : put (z, j.2.1) (take Subtype.val j.1 y.1 (put (x, j.2.2) s)) =
    (y.1 + x.1 + 1)⁻¹ • secondB (y.1 + x.1) (fun _ j => put (z, j.2.1) (put (x, j.2.2) (take Subtype.val j.1 y.1 s))) i j := by
  rw [take_even]
  simp only [secondB, Fintype.sum_bool]
  split_ifs <;> simp only [map_add, map_smul, map_zero]

theorem put_one (y z x : Wide) (s : States Wide) (i j : Triple) : put (x, j.2.2) (take Subtype.val j.1 y.1 (put (z, j.2.1) s)) =
    (y.1 + z.1 + 1)⁻¹ • secondA (y.1 + z.1) (fun _ j => put (x, j.2.2) (put (z, j.2.1) (take Subtype.val j.1 y.1 s))) i j := by
  rw [take_even]
  simp only [secondA, Fintype.sum_bool]
  split_ifs <;> simp only [map_add, map_smul, map_zero]

theorem even_split (k l s t : ℂ) (W V : Triple → Triple → States Wide) (i j : Triple) : secondA s (secondB t fun i j => k • W i j - swapSecond l V i j) i j = k • secondA s (secondB t W) i j - secondA s (secondB t (swapSecond l V)) i j := by
  simp only [secondA, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem take_change (y z x : Wide) (s : States Wide) (j : Triple) : take Subtype.val j.1 y.1 (change z x j.2.1 j.2.2 s) =
    ((y.1 + z.1 + 1)⁻¹ * (y.1 + x.1 + 1)⁻¹) • secondA (y.1 + z.1) (secondB (y.1 + x.1) fun _ j => change z x j.2.1 j.2.2 (take Subtype.val j.1 y.1 s)) j j := by
  have w : ∀ j : Triple, take Subtype.val j.1 y.1 (put (z, j.2.1) (put (x, j.2.2) s)) = ((y.1 + z.1 + 1)⁻¹ * (y.1 + x.1 + 1)⁻¹) •
      secondA (y.1 + z.1) (secondB (y.1 + x.1) fun _ j => put (z, j.2.1) (put (x, j.2.2) (take Subtype.val j.1 y.1 s))) j j := fun j => by
    rw [take_one y z (fun d => put (x, d) s) j j, funext fun i => funext fun j => put_two y z x s i j, even_A, smul_smul]
  have v : ∀ i j : Triple, take Subtype.val j.1 y.1 (put (x, j.2.2) (put (z, j.2.1) s)) = ((y.1 + z.1 + 1)⁻¹ * (y.1 + x.1 + 1)⁻¹) •
      secondB (y.1 + x.1) (secondA (y.1 + z.1) fun _ j => put (x, j.2.2) (put (z, j.2.1) (take Subtype.val j.1 y.1 s))) i j := fun i j => by
    rw [take_two y x (fun d => put (z, d) s) i j, funext fun i => funext fun j => put_one y z x s i j, even_B, smul_smul, mul_comm]
  have k := congrFun (congrFun (second_braid (y.1 + z.1) (y.1 + x.1) fun _ j => put (x, j.2.2) (put (z, j.2.1) (take Subtype.val j.1 y.1 s))) j) j
  have e : y.1 + z.1 - (y.1 + x.1) = z.1 - x.1 := by ring
  rw [e] at k
  have d : (fun (_ : Triple) (j : Triple) => change z x j.2.1 j.2.2 (take Subtype.val j.1 y.1 s)) = fun i j => (z.1 - x.1 + 1) • (fun (_ : Triple) (j : Triple) => put (z, j.2.1) (put (x, j.2.2) (take Subtype.val j.1 y.1 s))) i j -
      swapSecond (z.1 - x.1) (fun _ j => put (x, j.2.2) (put (z, j.2.1) (take Subtype.val j.1 y.1 s))) i j := rfl
  rw [d, even_split, ← k, change, map_sub, map_add, map_smul, map_smul, w, v j j, v j (j.1, j.2.2, j.2.1)]
  simp only [swapSecond]
  module

/-- All combinations of differences of orders. -/
noncomputable def changes (z x : Wide) : Submodule ℂ (States Wide) := Submodule.span ℂ {u | ∃ b d s, u = change z x b d s}

/-- **The two orders of two letters differ by nothing that can be seen.** -/
theorem change_null (z x : Wide) (b d : Bool) (s : States Wide) : change z x b d s ∈ nulls := by
  refine null_of (changes z x) (fun u hu => ?_) (fun u hu f y => ?_) (Submodule.subset_span ⟨b, d, s, rfl⟩)
  · induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨b, d, s, rfl⟩ := h
      simp only [change, map_sub, map_add, map_smul, clear_put]
      cases b <;> cases d <;> simp [add_mul]
    | zero => simp
    | add u u' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul k u _ h => rw [map_smul, h, smul_zero]
  · induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨b, d, s, rfl⟩ := h
      rw [take_change y z x s (f, b, d)]
      refine Submodule.smul_mem _ _ ?_
      have base : ∀ i j : Triple, (fun _ j : Triple => change z x j.2.1 j.2.2 (take Subtype.val j.1 y.1 s)) i j ∈ changes z x := fun i j => Submodule.subset_span ⟨_, _, _, rfl⟩
      have sA : ∀ (k : ℂ) (F : Triple → Triple → States Wide), (∀ i j, F i j ∈ changes z x) → ∀ i j, secondA k F i j ∈ changes z x := fun k F h i j => Submodule.add_mem _ (Submodule.smul_mem _ _ (h _ _)) (by
        split_ifs
        · exact Submodule.sum_mem _ fun m _ => h _ _
        · exact Submodule.zero_mem _)
      have sB : ∀ (k : ℂ) (F : Triple → Triple → States Wide), (∀ i j, F i j ∈ changes z x) → ∀ i j, secondB k F i j ∈ changes z x := fun k F h i j => Submodule.add_mem _ (Submodule.smul_mem _ _ (h _ _)) (by
        split_ifs
        · exact Submodule.sum_mem _ fun m _ => h _ _
        · exact Submodule.zero_mem _)
      exact sA _ _ (sB _ _ base) _ _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u u' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul k u _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- The words that can be seen. -/
abbrev Wave := States Wide ⧸ nulls

/-- The state that a combination of words stands for. -/
noncomputable def wave : States Wide →ₗ[ℂ] Wave := nulls.mkQ

/-- The empty word. -/
noncomputable def still : Wave := wave bare

/-- A letter in front. -/
noncomputable def add (b : Bool) (z : Wide) : Wave →ₗ[ℂ] Wave := nulls.mapQ nulls (put (z, b)) fun _ h => null_put h _

/-- A letter taken away. -/
noncomputable def drop (b : Bool) (y : Wide) : Wave →ₗ[ℂ] Wave := nulls.mapQ nulls (take Subtype.val b y.1) fun _ h => null_take h b y

theorem add_wave (b : Bool) (z : Wide) (s : States Wide) : add b z (wave s) = wave (put (z, b) s) := rfl

theorem drop_wave (b : Bool) (y : Wide) (s : States Wide) : drop b y (wave s) = wave (take Subtype.val b y.1 s) := rfl

theorem wave_surjective : Function.Surjective wave := Submodule.mkQ_surjective _

theorem drop_add (b d : Bool) (y z : Wide) (q : Wave) : drop b y (add d z q) = if b = d then add d z (drop b y q) + (y.1 + z.1 + 1)⁻¹ • add (!d) z (drop (!b) y q) else (1 - (y.1 + z.1 + 1)⁻¹) • add d z (drop b y q) := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  simp only [add_wave, drop_wave, take_put]
  split_ifs <;> simp only [map_add, map_smul]

theorem drop_still (b : Bool) (y : Wide) : drop b y still = if b then 0 else still := by
  rw [still, drop_wave, take_bare]
  split_ifs
  · exact map_zero _
  · rfl

/-- The rule for exchanging two letters. -/
theorem order (z x : Wide) (b d : Bool) (q : Wave) : (z.1 - x.1 + 1) • add b z (add d x q) = (z.1 - x.1) • add d x (add b z q) + add b x (add d z q) := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  have k := (Submodule.Quotient.mk_eq_zero nulls).mpr (change_null z x b d s)
  have k' : wave (change z x b d s) = 0 := k
  rw [change, map_sub, map_add, map_smul, map_smul, sub_eq_zero] at k'
  exact k'

/-- A letter along acts on the empty word like nothing. -/
theorem along_still (z : Wide) : add false z still = still := by
  have : put (z, false) bare - bare ∈ nulls := by
    refine null_of (Submodule.span ℂ {put (z, false) bare - bare}) (fun x hx => ?_) (fun x hx b y => ?_) (Submodule.mem_span_singleton_self _)
    · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [clear_put]
    · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, map_sub, take_put, take_bare, take_bare]
      refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr ?_)
      cases b
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  exact sub_eq_zero.mp ((map_sub wave _ _).symm.trans ((Submodule.Quotient.mk_eq_zero nulls).mpr this))

#print axioms null_take
#print axioms null_put
#print axioms null_of
#print axioms wide_ne
#print axioms take_even
#print axioms even_A
#print axioms even_B
#print axioms take_one
#print axioms take_two
#print axioms put_two
#print axioms put_one
#print axioms even_split
#print axioms take_change
#print axioms change_null
#print axioms add_wave
#print axioms drop_wave
#print axioms wave_surjective
#print axioms drop_add
#print axioms drop_still
#print axioms order
#print axioms along_still
end Fused
