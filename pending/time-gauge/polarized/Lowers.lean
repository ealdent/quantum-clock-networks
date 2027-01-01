import Crossed

/- **Several unwanted parts at once.** The operator `T^{21}` with a minus takes the waves `T^{11}` to something else. Here it is applied several times, at different points. The other operators can be moved through such products, and what comes out are again such products, with bounded numbers in front, as long as the points keep a distance. The same holds when one more wave is added. -/
namespace Lowers
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Meek Gathered Weber Crossed
open scoped ComplexConjugate InnerProductSpace

/-- The operator at the points of a list. -/
noncomputable def drops (V : List Right) (q : Waves) : Waves := V.foldr (fun y p => remove true false y p) q

theorem drops_cons (y : Right) (V : List Right) (q : Waves) : drops (y :: V) q = remove true false y (drops V q) := rfl

theorem down_comm (u v : Right) (q : Waves) : remove true false u (remove true false v q) = remove true false v (remove true false u q) := by
  have key : ∀ u v : Right, v.1 - u.1 + 1 ≠ 0 → ∀ q : State, lower true false u (lower true false v q) = lower true false v (lower true false u q) := fun u v h q => by
    have o := lower_order u v true false true false q
    have t : (v.1 - u.1 + 1) • lower true false u (lower true false v q) = (v.1 - u.1 + 1) • lower true false v (lower true false u q) := by
      rw [add_smul, add_smul, one_smul, one_smul]
      exact o
    rw [← one_smul ℂ (lower true false u (lower true false v q)), ← inv_mul_cancel₀ h, mul_smul, t, ← mul_smul, inv_mul_cancel₀ h, one_smul]
  by_cases h : v.1 - u.1 + 1 = 0
  · refine (key v u (fun e => ?_) q).symm
    have : (v.1 - u.1 + 1) + (u.1 - v.1 + 1) = 2 := by ring
    rw [h, e] at this
    norm_num at this
  · exact key u v h q

/-- The order of the points does not matter. -/
theorem drops_perm {V V' : List Right} (h : V.Perm V') (q : Waves) : drops V q = drops V' q := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [drops_cons, drops_cons, ih]
  | swap x y l => exact down_comm y x _
  | trans _ _ h1 h2 => exact h1.trans h2

section order
variable {w u : Right} (n : w.1 - u.1 ≠ 0) (q : Waves)
include n

theorem pass_first : remove false false w (remove true false u q) = (1 - (w.1 - u.1)⁻¹) • remove true false u (remove false false w q) + (w.1 - u.1)⁻¹ • remove true false w (remove false false u q) := by
  have o := lower_order w u false false true false q
  have n' : u.1 - w.1 ≠ 0 := fun e => n (by rw [← neg_sub, e, neg_zero])
  have h : lower false false w (lower true false u q) = (u.1 - w.1)⁻¹ • ((u.1 - w.1) • lower true false u (lower false false w q) + lower true false u (lower false false w q) - lower true false w (lower false false u q)) := by
    rw [← o, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ n', one_smul]
  show lower false false w (lower true false u q) = (1 - (w.1 - u.1)⁻¹) • lower true false u (lower false false w q) + (w.1 - u.1)⁻¹ • lower true false w (lower false false u q)
  rw [h, show (u.1 - w.1)⁻¹ = -(w.1 - u.1)⁻¹ by rw [← inv_neg, neg_sub]]
  match_scalars <;> field_simp
  ring

theorem pass_side : remove false true w (remove true false u q) = remove true false u (remove false true w q) + (w.1 - u.1)⁻¹ • (remove true true w (remove false false u q) - remove true true u (remove false false w q)) := by
  have o := lower_order w u false true true false q
  have n' : u.1 - w.1 ≠ 0 := fun e => n (by rw [← neg_sub, e, neg_zero])
  have h : lower false true w (lower true false u q) = (u.1 - w.1)⁻¹ • ((u.1 - w.1) • lower true false u (lower false true w q) + lower true true u (lower false false w q) - lower true true w (lower false false u q)) := by
    rw [← o, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ n', one_smul]
  show lower false true w (lower true false u q) = lower true false u (lower false true w q) + (w.1 - u.1)⁻¹ • (lower true true w (lower false false u q) - lower true true u (lower false false w q))
  rw [h, show (u.1 - w.1)⁻¹ = -(w.1 - u.1)⁻¹ by rw [← inv_neg, neg_sub]]
  match_scalars <;> field_simp
  ring

theorem pass_last : remove true true w (remove true false u q) = (1 + (w.1 - u.1)⁻¹) • remove true false u (remove true true w q) - (w.1 - u.1)⁻¹ • remove true false w (remove true true u q) := by
  have o1 := lower_order w u true true true false q
  have o2 := lower_order u w true true true false q
  show lower true true w (lower true false u q) = (1 + (w.1 - u.1)⁻¹) • lower true false u (lower true true w q) - (w.1 - u.1)⁻¹ • lower true false w (lower true true u q)
  generalize lower true true w (lower true false u q) = X at *
  generalize lower true true u (lower true false w q) = Y at *
  generalize lower true false u (lower true true w q) = U at *
  generalize lower true false w (lower true true u q) = W at *
  have f : ((w.1 - u.1) * (w.1 - u.1)) • X = ((w.1 - u.1) * (w.1 - u.1)) • ((1 + (w.1 - u.1)⁻¹) • U - (w.1 - u.1)⁻¹ • W) := by
    have g : ((w.1 - u.1) * (w.1 - u.1)) • ((1 + (w.1 - u.1)⁻¹) • U - (w.1 - u.1)⁻¹ • W) = ((w.1 - u.1) * (w.1 - u.1) + (w.1 - u.1)) • U - (w.1 - u.1) • W := by
      match_scalars <;> field_simp
    rw [g]
    linear_combination (norm := module) (-(1 + (w.1 - u.1)) : ℂ) • o1 - o2
  have m : (w.1 - u.1) * (w.1 - u.1) ≠ 0 := mul_ne_zero n n
  rw [← one_smul ℂ X, ← inv_mul_cancel₀ m, mul_smul, f, ← mul_smul, inv_mul_cancel₀ m, one_smul]
end order

/-- Combinations of such products with points from the pool `P`. The numbers in front add up to at most the number in the third place, and the length of each product fulfils `I`. -/
inductive Comb (S : Waves) (P : List Right) (I : ℕ → Prop) : ℝ → Waves → Prop
  | word {V : List Right} (nd : V.Nodup) (sub : V ⊆ P) (len : I V.length) : Comb S P I 1 (drops V S)
  | zero : Comb S P I 0 0
  | add {C C' : ℝ} {p q : Waves} : Comb S P I C p → Comb S P I C' q → Comb S P I (C + C') (p + q)
  | smul {C B : ℝ} {m : ℂ} {p : Waves} (h : ‖m‖ ≤ B) : Comb S P I C p → Comb S P I (B * C) (m • p)
  | le {C C' : ℝ} {p : Waves} (h : C ≤ C') : Comb S P I C p → Comb S P I C' p

section comb
variable {S : Waves} {P P' : List Right} {I I' : ℕ → Prop} {C C' : ℝ} {q p : Waves}

theorem Comb.nonneg (h : Comb S P I C q) : 0 ≤ C := by
  induction h with
  | word => exact zero_le_one
  | zero => exact le_rfl
  | add _ _ h1 h2 => exact add_nonneg h1 h2
  | smul h _ ih => exact mul_nonneg ((norm_nonneg _).trans h) ih
  | le h _ ih => exact ih.trans h

theorem Comb.norm {X : ℝ} (X0 : 0 ≤ X) (hX : ∀ V : List Right, V.Nodup → V ⊆ P → I V.length → ‖drops V S‖ ≤ X) (h : Comb S P I C q) : ‖q‖ ≤ C * X := by
  induction h with
  | word nd sub len => rw [one_mul]; exact hX _ nd sub len
  | zero => simp
  | add _ _ h1 h2 => rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  | smul h _ ih => rw [norm_smul, mul_assoc]; exact mul_le_mul h ih (norm_nonneg _) ((norm_nonneg _).trans h)
  | le h _ ih => exact ih.trans (mul_le_mul_of_nonneg_right h X0)

/-- What a linear map does to the products it does to the combinations. -/
theorem Comb.push (F : Waves →ₗ[ℂ] Waves) {B : ℝ} (B0 : 0 ≤ B) (hF : ∀ V : List Right, V.Nodup → V ⊆ P → I V.length → Comb S P' I' B (F (drops V S))) (h : Comb S P I C q) : Comb S P' I' (C * B) (F q) := by
  induction h with
  | word nd sub len => rw [one_mul]; exact hF _ nd sub len
  | zero => rw [zero_mul, map_zero]; exact Comb.zero
  | add _ _ h1 h2 => rw [add_mul, map_add]; exact h1.add h2
  | smul h _ ih => rw [map_smul, mul_assoc]; exact ih.smul h
  | le h _ ih => exact ih.le (mul_le_mul_of_nonneg_right h B0)

theorem Comb.mono (hP : P ⊆ P') (hI : ∀ n, I n → I' n) (h : Comb S P I C q) : Comb S P' I' C q := by
  have := h.push LinearMap.id (B := 1) zero_le_one fun V a b c => Comb.word a (b.trans hP) (hI _ c)
  rwa [mul_one] at this

/-- One more point. -/
theorem Comb.more {u : Right} (hu : u ∉ P) (hI : ∀ n, I n → I' (n + 1)) (h : Comb S P I C q) : Comb S (u :: P) I' C (remove true false u q) := by
  have := h.push (remove true false u) (B := 1) zero_le_one fun V a b c => by
    rw [← drops_cons]
    exact Comb.word (List.nodup_cons.mpr ⟨fun h => hu (b h), a⟩) (List.cons_subset_cons u b) (hI _ c)
  rwa [mul_one] at this

theorem Comb.sub (h : Comb S P I C q) (h' : Comb S P I C' p) : Comb S P I (C + C') (q - p) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ p]
  refine h.add ?_
  have := h'.smul (B := 1) (m := -1) (by simp)
  rwa [one_mul] at this
end comb

section act
variable {r : List Right} {Q : Set Right} {K : ℝ} (apart : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 2 ≤ ‖u.1 - v.1‖) (small : ∀ u ∈ Q, ‖gain r u.1‖ ≤ K ∧ ‖loss r u.1‖ ≤ K)
include apart small

/-- **The operator `T^{11}` before such a product.** -/
theorem act_first (V : List Right) (nd : V.Nodup) (hV : ∀ v ∈ V, v ∈ Q) : ∀ w ∈ Q, w ∉ V → Comb (crest r) (w :: V) (· = V.length) (2 ^ V.length * K) (remove false false w (drops V (crest r))) := by
  induction V with
  | nil =>
    intro w hw _
    have h : Comb (crest r) [w] (· = 0) 1 (drops [] (crest r)) := Comb.word List.nodup_nil (List.nil_subset _) rfl
    show Comb (crest r) [w] (· = 0) (2 ^ 0 * K) (remove false false w (crest r))
    rw [down]
    exact (h.smul (small w hw).1).le (by simp)
  | cons u V ih =>
    intro w hw hwV
    obtain ⟨huV, nd'⟩ := List.nodup_cons.mp nd
    have wu : w ≠ u := fun e => hwV (e ▸ List.mem_cons_self)
    have wV : w ∉ V := fun h => hwV (List.mem_cons_of_mem _ h)
    have hV' : ∀ v ∈ V, v ∈ Q := fun v hv => hV v (List.mem_cons_of_mem _ hv)
    have hu := hV u List.mem_cons_self
    have two := apart w hw u hu wu
    have n : w.1 - u.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have i : ‖(w.1 - u.1)⁻¹‖ ≤ 1 / 2 := by rw [norm_inv]; exact (inv_anti₀ two_pos two).trans (le_of_eq (one_div _).symm)
    have i' : ‖1 - (w.1 - u.1)⁻¹‖ ≤ 3 / 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    rw [drops_cons, pass_first n, List.length_cons]
    have a := ((ih nd' hV' w hw wV).more (I' := (· = V.length + 1)) (u := u) (by rw [List.mem_cons]; push_neg; exact ⟨Ne.symm wu, huV⟩) (fun n h => by rw [h])).smul i'
    have b := ((ih nd' hV' u hu huV).more (I' := (· = V.length + 1)) (u := w) (by rw [List.mem_cons]; push_neg; exact ⟨wu, wV⟩) (fun n h => by rw [h])).smul i
    refine ((a.mono (List.Perm.swap w u V).subset fun _ h => h).add b).le (le_of_eq ?_)
    ring

/-- **The operator `T^{22}` before such a product.** -/
theorem act_last (V : List Right) (nd : V.Nodup) (hV : ∀ v ∈ V, v ∈ Q) : ∀ w ∈ Q, w ∉ V → Comb (crest r) (w :: V) (· = V.length) (2 ^ V.length * K) (remove true true w (drops V (crest r))) := by
  induction V with
  | nil =>
    intro w hw _
    have h : Comb (crest r) [w] (· = 0) 1 (drops [] (crest r)) := Comb.word List.nodup_nil (List.nil_subset _) rfl
    show Comb (crest r) [w] (· = 0) (2 ^ 0 * K) (remove true true w (crest r))
    rw [last]
    exact (h.smul (small w hw).2).le (by simp)
  | cons u V ih =>
    intro w hw hwV
    obtain ⟨huV, nd'⟩ := List.nodup_cons.mp nd
    have wu : w ≠ u := fun e => hwV (e ▸ List.mem_cons_self)
    have wV : w ∉ V := fun h => hwV (List.mem_cons_of_mem _ h)
    have hV' : ∀ v ∈ V, v ∈ Q := fun v hv => hV v (List.mem_cons_of_mem _ hv)
    have hu := hV u List.mem_cons_self
    have two := apart w hw u hu wu
    have n : w.1 - u.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have i : ‖(w.1 - u.1)⁻¹‖ ≤ 1 / 2 := by rw [norm_inv]; exact (inv_anti₀ two_pos two).trans (le_of_eq (one_div _).symm)
    have i' : ‖1 + (w.1 - u.1)⁻¹‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [drops_cons, pass_last n, List.length_cons]
    have a := ((ih nd' hV' w hw wV).more (I' := (· = V.length + 1)) (u := u) (by rw [List.mem_cons]; push_neg; exact ⟨Ne.symm wu, huV⟩) (fun n h => by rw [h])).smul i'
    have b := ((ih nd' hV' u hu huV).more (I' := (· = V.length + 1)) (u := w) (by rw [List.mem_cons]; push_neg; exact ⟨wu, wV⟩) (fun n h => by rw [h])).smul i
    refine ((a.mono (List.Perm.swap w u V).subset fun _ h => h).sub b).le (le_of_eq ?_)
    ring

variable (K0 : 0 ≤ K)
include K0

/-- **The operator `T^{12}` before such a product** takes one point away. What is left is small if the new point is far from the others. -/
theorem act_side {h : ℝ} (h0 : 0 < h) (V : List Right) (nd : V.Nodup) (hV : ∀ v ∈ V, v ∈ Q) : ∀ w ∈ Q, w ∉ V → (∀ v ∈ V, h ≤ ‖w.1 - v.1‖) → Comb (crest r) (w :: V) (· + 1 = V.length) (h⁻¹ * (4 ^ V.length * K ^ 2)) (remove false true w (drops V (crest r))) := by
  induction V with
  | nil =>
    intro w hw _ _
    show Comb (crest r) [w] (· + 1 = 0) _ (remove false true w (crest r))
    rw [side]
    exact Comb.zero.le (by positivity)
  | cons u V ih =>
    intro w hw hwV far
    obtain ⟨huV, nd'⟩ := List.nodup_cons.mp nd
    have wu : w ≠ u := fun e => hwV (e ▸ List.mem_cons_self)
    have wV : w ∉ V := fun h => hwV (List.mem_cons_of_mem _ h)
    have hV' : ∀ v ∈ V, v ∈ Q := fun v hv => hV v (List.mem_cons_of_mem _ hv)
    have hu := hV u List.mem_cons_self
    have f := far u List.mem_cons_self
    have n : w.1 - u.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have i : ‖(w.1 - u.1)⁻¹‖ ≤ h⁻¹ := by rw [norm_inv]; exact inv_anti₀ h0 f
    rw [drops_cons, pass_side n, List.length_cons]
    have a := (ih nd' hV' w hw wV fun v hv => far v (List.mem_cons_of_mem _ hv)).more (I' := (· + 1 = V.length + 1)) (u := u) (by rw [List.mem_cons]; push_neg; exact ⟨Ne.symm wu, huV⟩) (fun n h => by rw [h])
    have P2 : (0 : ℝ) ≤ 2 ^ V.length * K := by positivity
    have b : Comb (crest r) (w :: u :: V) (· + 1 = V.length + 1) (2 ^ V.length * K * (2 ^ V.length * K)) (remove true true w (remove false false u (drops V (crest r)))) :=
      (act_first apart small V nd' hV' u hu huV).push _ P2 fun V' c1 c2 c3 => by
        have c := act_last apart small V' c1 (fun v hv => (List.mem_cons.mp (c2 hv)).elim (fun e => e ▸ hu) (hV' v)) w hw (fun hh => hwV (c2 hh))
        rw [c3] at c
        exact c.mono (List.cons_subset_cons w c2) fun n h => by rw [h]
    have b' : Comb (crest r) (u :: w :: V) (· + 1 = V.length + 1) (2 ^ V.length * K * (2 ^ V.length * K)) (remove true true u (remove false false w (drops V (crest r)))) :=
      (act_first apart small V nd' hV' w hw wV).push _ P2 fun V' c1 c2 c3 => by
        have c := act_last apart small V' c1 (fun v hv => (List.mem_cons.mp (c2 hv)).elim (fun e => e ▸ hw) (hV' v)) u hu (fun hh => (List.mem_cons.mp (c2 hh)).elim (Ne.symm wu) huV)
        rw [c3] at c
        exact c.mono (List.cons_subset_cons u c2) fun n h => by rw [h]
    refine ((a.mono (List.Perm.swap w u V).subset fun _ h => h).add ((b.sub (b'.mono (List.Perm.swap w u V).subset fun _ h => h)).smul i)).le ?_
    have e : (2 : ℝ) ^ V.length * K * (2 ^ V.length * K) = 4 ^ V.length * K ^ 2 := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    rw [e, pow_succ (4 : ℝ)]
    have : 0 ≤ h⁻¹ * (4 ^ V.length * K ^ 2) := by positivity
    nlinarith

/-- **`T^{11}` at a far point** is a number on such a product, up to a small rest. -/
theorem act_far {h : ℝ} (h2 : 2 ≤ h) (V : List Right) (nd : V.Nodup) (hV : ∀ v ∈ V, v ∈ Q) : ∀ w ∈ Q, w ∉ V → (∀ v ∈ V, h ≤ ‖w.1 - v.1‖) →
    ∃ m : ℂ, ∃ q, remove false false w (drops V (crest r)) = m • drops V (crest r) + q ∧ ‖m‖ ≤ ‖gain r w.1‖ * (1 + h⁻¹) ^ V.length ∧ Comb (crest r) (w :: V) (· = V.length) (h⁻¹ * (4 ^ V.length * K)) q := by
  have h0 : 0 < h := by linarith
  have hi : h⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos h2
  induction V with
  | nil =>
    intro w hw _ _
    refine ⟨gain r w.1, 0, ?_, by simp, Comb.zero.le (by positivity)⟩
    show remove false false w (crest r) = _
    rw [down, add_zero]
    rfl
  | cons u V ih =>
    intro w hw hwV far
    obtain ⟨huV, nd'⟩ := List.nodup_cons.mp nd
    have wu : w ≠ u := fun e => hwV (e ▸ List.mem_cons_self)
    have wV : w ∉ V := fun h => hwV (List.mem_cons_of_mem _ h)
    have hV' : ∀ v ∈ V, v ∈ Q := fun v hv => hV v (List.mem_cons_of_mem _ hv)
    have hu := hV u List.mem_cons_self
    have f := far u List.mem_cons_self
    have n : w.1 - u.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have i : ‖(w.1 - u.1)⁻¹‖ ≤ h⁻¹ := by rw [norm_inv]; exact inv_anti₀ h0 f
    have i' : ‖1 - (w.1 - u.1)⁻¹‖ ≤ 1 + h⁻¹ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    obtain ⟨m, q, e, hm, hq⟩ := ih nd' hV' w hw wV fun v hv => far v (List.mem_cons_of_mem _ hv)
    have a := (hq.more (I' := (· = V.length + 1)) (u := u) (by rw [List.mem_cons]; push_neg; exact ⟨Ne.symm wu, huV⟩) (fun n h => by rw [h])).smul i'
    have b := ((act_first apart small V nd' hV' u hu huV).more (I' := (· = V.length + 1)) (u := w) (by rw [List.mem_cons]; push_neg; exact ⟨wu, wV⟩) (fun n h => by rw [h])).smul i
    refine ⟨(1 - (w.1 - u.1)⁻¹) * m, _, ?_, ?_, ((a.mono (List.Perm.swap w u V).subset fun _ h => h).add b).le ?_⟩
    · rw [drops_cons, pass_first n, e, map_add, map_smul, smul_add, smul_smul, add_assoc]
    · rw [norm_mul, List.length_cons, pow_succ]
      calc _ ≤ (1 + h⁻¹) * (‖gain r w.1‖ * (1 + h⁻¹) ^ V.length) := mul_le_mul i' hm (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [List.length_cons, pow_succ]
      have p : (2 : ℝ) ^ V.length ≤ 4 ^ V.length := pow_le_pow_left₀ zero_le_two (by norm_num) _
      have hh : 0 < h⁻¹ := inv_pos.mpr h0
      have A : 0 ≤ h⁻¹ * (4 ^ V.length * K) := by positivity
      have B : h⁻¹ * (2 ^ V.length * K) ≤ h⁻¹ * (4 ^ V.length * K) := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right hi A]

variable {P : List Right} {I I' : ℕ → Prop} {C : ℝ} {q : Waves} {N : ℕ}

theorem push_first (hP : ∀ v ∈ P, v ∈ Q) (hI : ∀ n, I n → n ≤ N) {w : Right} (hw : w ∈ Q) (hwP : w ∉ P) (h : Comb (crest r) P I C q) : Comb (crest r) (w :: P) I (C * (2 ^ N * K)) (remove false false w q) :=
  h.push _ (by positivity) fun V a b c => ((act_first apart small V a (fun v hv => hP v (b hv)) w hw fun h => hwP (b h)).mono (List.cons_subset_cons w b) fun n h => by rw [h]; exact c).le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hI _ c)) K0)

theorem push_last (hP : ∀ v ∈ P, v ∈ Q) (hI : ∀ n, I n → n ≤ N) {w : Right} (hw : w ∈ Q) (hwP : w ∉ P) (h : Comb (crest r) P I C q) : Comb (crest r) (w :: P) I (C * (2 ^ N * K)) (remove true true w q) :=
  h.push _ (by positivity) fun V a b c => ((act_last apart small V a (fun v hv => hP v (b hv)) w hw fun h => hwP (b h)).mono (List.cons_subset_cons w b) fun n h => by rw [h]; exact c).le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hI _ c)) K0)

theorem push_side {h : ℝ} (h0 : 0 < h) (hP : ∀ v ∈ P, v ∈ Q) (hI : ∀ n, I n → n ≤ N) (hI' : ∀ n, I (n + 1) → I' n) {w : Right} (hw : w ∈ Q) (hwP : w ∉ P) (far : ∀ v ∈ P, h ≤ ‖w.1 - v.1‖) (l : Comb (crest r) P I C q) :
    Comb (crest r) (w :: P) I' (C * (h⁻¹ * (4 ^ N * K ^ 2))) (remove false true w q) :=
  l.push _ (by positivity) fun V a b c => ((act_side apart small K0 h0 V a (fun v hv => hP v (b hv)) w hw (fun h => hwP (b h)) fun v hv => far v (b hv)).mono (List.cons_subset_cons w b) fun n h => hI' _ (by rw [h]; exact c)).le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hI _ c)) (by positivity)) (by positivity))
end act

section make
variable (y z : Right) (q : Waves)

theorem poles : y.1 + z.1 - 1 ≠ 0 ∧ y.1 + z.1 + 1 ≠ 0 ∧ ((y.1 + z.1) ^ 2 - 1)⁻¹ = (y.1 + z.1 - 1)⁻¹ * (y.1 + z.1 + 1)⁻¹ :=
  ⟨sum_ne' y z, dist_ne y z, by rw [← mul_inv]; congr 1; ring⟩

theorem make_first : remove true false y (create false false z q) = create false false z (remove true false y q) + (y.1 + z.1 - 1)⁻¹ • create true false z (remove false false y q)
    + (y.1 + z.1 + 1)⁻¹ • create false true z (remove true true y q) + ((y.1 + z.1 - 1)⁻¹ * (y.1 + z.1 + 1)⁻¹) • create true true z (remove false true y q) := by
  obtain ⟨n1, n2, e⟩ := poles y z
  have x := exchange true false false false y z q
  simp only [if_true, Fintype.sum_bool] at x
  rw [e] at x
  refine x.trans ?_
  show _ = entry false false z (lower true false y q) + (y.1 + z.1 - 1)⁻¹ • entry true false z (lower false false y q) + (y.1 + z.1 + 1)⁻¹ • entry false true z (lower true true y q) + ((y.1 + z.1 - 1)⁻¹ * (y.1 + z.1 + 1)⁻¹) • entry true true z (lower false true y q)
  match_scalars <;> field_simp

theorem make_second : remove true false y (create true false z q) = (1 + (y.1 + z.1 - 1)⁻¹) • create true false z (remove true false y q)
    + ((1 / 2) * ((y.1 + z.1 - 1)⁻¹ + (y.1 + z.1 + 1)⁻¹)) • create true true z (remove true true y q) := by
  obtain ⟨n1, n2, e⟩ := poles y z
  have x := exchange true false true false y z q
  simp only [if_true, Fintype.sum_bool] at x
  rw [e] at x
  refine x.trans ?_
  show _ = (1 + (y.1 + z.1 - 1)⁻¹) • entry true false z (lower true false y q) + ((1 / 2) * ((y.1 + z.1 - 1)⁻¹ + (y.1 + z.1 + 1)⁻¹)) • entry true true z (lower true true y q)
  match_scalars
  · field_simp
  · field_simp
    ring

theorem make_third : remove true false y (create false true z q) = (1 - (y.1 + z.1 + 1)⁻¹) • create false true z (remove true false y q)
    + ((1 / 2) * ((y.1 + z.1 - 1)⁻¹ + (y.1 + z.1 + 1)⁻¹)) • create true true z (remove false false y q) := by
  obtain ⟨n1, n2, e⟩ := poles y z
  have x := exchange true false false true y z q
  simp only [if_false, reduceCtorEq] at x
  rw [e] at x
  refine x.trans ?_
  show _ = (1 - (y.1 + z.1 + 1)⁻¹) • entry false true z (lower true false y q) + ((1 / 2) * ((y.1 + z.1 - 1)⁻¹ + (y.1 + z.1 + 1)⁻¹)) • entry true true z (lower false false y q)
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

theorem make_fourth : remove true false y (create true true z q) = (1 + (y.1 + z.1 - 1)⁻¹ * (y.1 + z.1 + 1)⁻¹) • create true true z (remove true false y q) := by
  obtain ⟨n1, n2, e⟩ := poles y z
  have x := exchange true false true true y z q
  simp only [if_false, reduceCtorEq] at x
  rw [e] at x
  refine x.trans ?_
  show _ = (1 + (y.1 + z.1 - 1)⁻¹ * (y.1 + z.1 + 1)⁻¹) • entry true true z (lower true false y q)
  match_scalars
  field_simp
  ring
end make

/-- **One more wave** moves through a product of `n` operators. The other kinds of waves appear with small numbers in front, and with fewer operators. -/
theorem passes {K : ℝ} (K0 : 0 ≤ K) (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r : List Right} {Q : Set Right} {g : ℝ} {z : Right}, (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 2 ≤ ‖u.1 - v.1‖) → (∀ u ∈ Q, ‖gain r u.1‖ ≤ K ∧ ‖loss r u.1‖ ≤ K) → 2 ≤ g →
    (∀ u ∈ Q, ‖(u.1 + z.1 - 1)⁻¹‖ ≤ g⁻¹ ∧ ‖(u.1 + z.1 + 1)⁻¹‖ ≤ g⁻¹) → ∀ U : List Right, U.length = n → U.Nodup → (∀ u ∈ U, u ∈ Q) →
    ∃ A B D : Waves, drops U (create false false z (crest r)) = create false false z (drops U (crest r)) + create true false z A + create false true z B + create true true z D ∧
      Comb (crest r) U (· + 1 = n) (c * g⁻¹) A ∧ Comb (crest r) U (· + 1 = n) (c * g⁻¹) B ∧ Comb (crest r) U (· + 2 = n) (c * (g⁻¹ * g⁻¹)) D := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun _ _ _ _ U hU _ _ => ⟨0, 0, 0, ?_, ?_, ?_, ?_⟩⟩
    · rw [List.length_eq_zero_iff.mp hU, map_zero, map_zero, map_zero, add_zero, add_zero, add_zero]
      rfl
    · rw [zero_mul]; exact Comb.zero
    · rw [zero_mul]; exact Comb.zero
    · rw [zero_mul]; exact Comb.zero
  | succ n ih =>
    obtain ⟨c, c0, hc⟩ := ih
    refine ⟨2 ^ n * K + 4 ^ n * K ^ 2 + 2 * (c * (2 ^ n * K)) + 2 * c, by positivity, fun {r Q g z} apart small g2 near U hU nd hQ => ?_⟩
    obtain ⟨y, V, rfl⟩ := List.exists_cons_of_length_eq_add_one hU
    rw [List.length_cons, Nat.add_right_cancel_iff] at hU
    obtain ⟨yV, nd'⟩ := List.nodup_cons.mp nd
    have hy := hQ y List.mem_cons_self
    have hV : ∀ v ∈ V, v ∈ Q := fun v hv => hQ v (List.mem_cons_of_mem _ hv)
    obtain ⟨A, B, D, e, hA, hB, hD⟩ := hc apart small g2 near V hU nd' hV
    have g0 : 0 < g := by linarith
    have gi : g⁻¹ ≤ 1 / 2 := (inv_anti₀ two_pos g2).trans (le_of_eq (one_div _).symm)
    have gp : 0 < g⁻¹ := inv_pos.mpr g0
    obtain ⟨i1, i2⟩ := near y hy
    generalize ha : (y.1 + z.1 - 1)⁻¹ = a at i1
    generalize hb : (y.1 + z.1 + 1)⁻¹ = b at i2
    have ab : ‖a * b‖ ≤ g⁻¹ * g⁻¹ := by rw [norm_mul]; exact mul_le_mul i1 i2 (norm_nonneg _) gp.le
    have a2 : ‖1 + a‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have b2 : ‖1 - b‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have ab2 : ‖1 + a * b‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; nlinarith)
    have m : ‖(1 / 2) * (a + b)‖ ≤ g⁻¹ := by
      rw [norm_mul]
      have := norm_add_le a b
      norm_num
      linarith
    have X := act_first apart small V nd' hV y hy yV
    have Y := act_last apart small V nd' hV y hy yV
    have W := act_side apart small K0 two_pos V nd' hV y hy yV fun v hv => apart y hy v (hV v hv) fun e => yV (e ▸ hv)
    rw [hU] at X Y W
    refine ⟨a • remove false false y (drops V (crest r)) + (1 + a) • remove true false y A, b • remove true true y (drops V (crest r)) + (1 - b) • remove true false y B,
      (a * b) • remove false true y (drops V (crest r)) + ((1 / 2) * (a + b)) • (remove true true y A + remove false false y B) + (1 + a * b) • remove true false y D, ?_, ?_, ?_, ?_⟩
    · rw [drops_cons, e, drops_cons]
      simp only [map_add, map_smul]
      rw [make_first, make_second, make_third, make_fourth, ha, hb]
      module
    · refine (((X.mono (fun _ h => h) (I' := (· + 1 = n + 1)) fun n h => by rw [h]).smul i1).add ((hA.more (I' := (· + 1 = n + 1)) yV fun k h => by omega).smul a2)).le ?_
      have : 0 ≤ g⁻¹ * (4 ^ n * K ^ 2 + 2 * (c * (2 ^ n * K))) := by positivity
      linarith
    · refine (((Y.mono (fun _ h => h) (I' := (· + 1 = n + 1)) fun n h => by rw [h]).smul i2).add ((hB.more (I' := (· + 1 = n + 1)) yV fun k h => by omega).smul b2)).le ?_
      have : 0 ≤ g⁻¹ * (4 ^ n * K ^ 2 + 2 * (c * (2 ^ n * K))) := by positivity
      linarith
    · have p1 := push_last apart small K0 (N := n) hV (fun k h => by omega) hy yV hA
      have p2 := push_first apart small K0 (N := n) hV (fun k h => by omega) hy yV hB
      refine ((((W.mono (fun _ h => h) (I' := (· + 2 = n + 1)) fun k h => by omega).smul ab).add ((((p1.add p2).mono (fun _ h => h) (I' := (· + 2 = n + 1)) fun k h => by omega)).smul m)).add ((hD.more (I' := (· + 2 = n + 1)) yV fun k h => by omega).smul ab2)).le ?_
      have : 0 ≤ g⁻¹ * g⁻¹ * (2 ^ n * K + 1 / 2 * (4 ^ n * K ^ 2)) := by positivity
      linarith

#print axioms drops_cons
#print axioms down_comm
#print axioms drops_perm
#print axioms pass_first
#print axioms pass_side
#print axioms pass_last
#print axioms Comb.nonneg
#print axioms Comb.norm
#print axioms Comb.push
#print axioms Comb.mono
#print axioms Comb.more
#print axioms Comb.sub
#print axioms act_first
#print axioms act_last
#print axioms act_side
#print axioms act_far
#print axioms push_first
#print axioms push_last
#print axioms push_side
#print axioms poles
#print axioms make_first
#print axioms make_second
#print axioms make_third
#print axioms make_fourth
#print axioms passes
end Lowers
