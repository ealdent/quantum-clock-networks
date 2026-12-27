import Cover

/-!
The finite scalar part of the two-block swap test. After tracing a pair of
normalized Hermitian basis words against the comparison channel at a port,
the kernel is diagonal, with weight one on the scalar, zero on input-only
labels and b_p>0 on output-active labels. Here we check this local arithmetic,
then that the sum of all surviving non-scalar diagonal terms is positive
exactly when no common order exists. The matrix trace, physical channel
implementation and completeness of an operator basis are proved on paper.
-/
open Lean.Grind ClockCover
namespace SwapCheck
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Label 0 denotes the scalar basis element on the whole block wire. -/
def δ (a b : Nat) : R := if a = b then 1 else 0

def kernel (b : R) (i o j q : Nat) : R :=
  δ i 0 * δ j 0 * δ o 0 * δ q 0 + b * δ i j * (δ o q - δ o 0 * δ q 0)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem local_swap (b : R) (i o j q : Nat) :
    kernel b i o j q =
    (if i = j ∧ o = q then (if o = 0 then (if i = 0 then 1 else 0) else b) else 0) := by
  unfold kernel δ
  grind

variable {T : Type} {n : Nat} (I O : T → Fin n → Prop)
open Classical in
noncomputable def factor (b : Fin n → R) (ts : List T) (p : Fin n) : R :=
  if ∃ t ∈ ts, O t p then b p else if ∃ t ∈ ts, I t p then 0 else 1

omit [Std.LawfulOrderLT R] in
theorem factor_cases {b : Fin n → R} (hb : ∀ p, 0 < b p) (ts : List T) (p : Fin n) :
    (0 < factor I O b ts p ∧ (∀ t ∈ ts, I t p → ∃ u ∈ ts, O u p)) ∨
    (factor I O b ts p = 0 ∧ ¬(∀ t ∈ ts, I t p → ∃ u ∈ ts, O u p)) := by
  unfold factor
  split
  · next h => exact .inl ⟨hb p, fun _ _ _ => h⟩
  · next h =>
    split
    · next hi =>
      obtain ⟨t, ht, he⟩ := hi
      exact .inr ⟨rfl, fun ok => h (ok t ht he)⟩
    · next hi => exact .inl ⟨OrderedRing.zero_lt_one, fun t ht hi' =>
        (hi ⟨t, ht, hi'⟩).elim⟩

def prod : List R → R
  | [] => 1
  | a :: l => a * prod l

omit [Std.LawfulOrderLT R] in
theorem product_cases {b : Fin n → R} (hb : ∀ p, 0 < b p) (ts : List T)
    (ps : List (Fin n)) :
    let v := prod (ps.map (factor I O b ts))
    let C := ∀ p ∈ ps, ∀ t ∈ ts, I t p → ∃ u ∈ ts, O u p
    (0 < v ∧ C) ∨ (v = 0 ∧ ¬C) := by
  induction ps with
  | nil => exact .inl ⟨OrderedRing.zero_lt_one, by simp⟩
  | cons p ps ih =>
    dsimp only at *
    simp only [List.map_cons, prod, List.mem_cons]
    rcases factor_cases I O hb ts p with ⟨hp, cp⟩ | ⟨hp, cp⟩
    · rcases ih with ⟨h, c⟩ | ⟨h, c⟩
      · exact .inl ⟨OrderedRing.mul_pos hp h, by grind⟩
      · exact .inr ⟨by rw [h]; grind, by grind⟩
    · exact .inr ⟨by rw [hp]; grind, by grind⟩

open Classical in
noncomputable def contribution (b : Fin n → R) (coeff : List T → R) (ts : List T) : R :=
  if ∃ p t, t ∈ ts ∧ O t p then
    (coeff ts)^2 * prod ((List.finRange n).map (factor I O b ts))
  else 0

theorem survives {b : Fin n → R} (hb : ∀ p, 0 < b p) {a : List T → R}
    (ha : ∀ ts, a ts ≠ 0) (ts : List T) :
    let v := contribution I O b a ts
    let C := Blocks I O (fun t => t ∈ ts)
    (0 < v ∧ C) ∨ (v = 0 ∧ ¬C) := by
  dsimp only [contribution, Blocks]
  split
  · next h =>
    have all (p : Fin n) : p ∈ List.finRange n := by
      have hh : p.val < (List.finRange n).length := by simp
      simpa using List.getElem_mem hh
    rcases product_cases I O hb ts (List.finRange n) with ⟨h', c⟩ | ⟨h', c⟩
    · exact .inl ⟨OrderedRing.mul_pos (OrderedRing.sq_pos (ha ts)) h',
        h, fun t ht p hi => c p (all p) t ht hi⟩
    · exact .inr ⟨by rw [h']; grind, fun k => c (fun p _ t ht => k.2 t ht p)⟩
  · next h => exact .inr ⟨rfl, fun k => h k.1⟩

theorem sum_cases {b : Fin n → R} (hb : ∀ p, 0 < b p) {a : List T → R}
    (ha : ∀ ts, a ts ≠ 0) (words : List (List T)) :
    let v := (words.map (contribution I O b a)).sum
    let C := ∃ ts ∈ words, Blocks I O (fun t => t ∈ ts)
    (0 < v ∧ C) ∨ (v = 0 ∧ ¬C) := by
  induction words with
  | nil => exact .inr ⟨rfl, by simp⟩
  | cons ts ws ih =>
    dsimp only at *
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    have k := survives I O hb ha ts
    dsimp only at k
    rcases k with ⟨h,c⟩ | ⟨h,c⟩ <;> rcases ih with ⟨h',c'⟩ | ⟨h',c'⟩
    · exact .inl ⟨by grind, ts, .inl rfl, c⟩
    · exact .inl ⟨by grind, ts, .inl rfl, c⟩
    · obtain ⟨t,ht,ct⟩ := c'
      exact .inl ⟨by grind, t, .inr ht, ct⟩
    · exact .inr ⟨by grind, by grind⟩

/-- T contains only active expansion terms, including the identity.
The formula for the excess is over all words of length n. -/
theorem excess_iff_no_order {b : Fin n → R} (hb : ∀ p, 0 < b p)
    {a : List T → R} (ha : ∀ ts, a ts ≠ 0) {words : List (List T)}
    (enum : ∀ ts, ts ∈ words ↔ ts.length = n) :
    0 < (words.map (contribution I O b a)).sum ↔ ¬Ordered I O := by
  rw [← exact_block_iff_no_order I O]
  rcases sum_cases I O hb ha words with ⟨h, ts, ht, c⟩ | ⟨h,c⟩
  · exact ⟨fun _ => ⟨ts, (enum ts).mp ht, c⟩, fun _ => h⟩
  · constructor
    · intro hh; rw [h] at hh; grind
    · rintro ⟨ts, len, k⟩
      exact (c ⟨ts, (enum ts).mpr len, k⟩).elim
end SwapCheck
