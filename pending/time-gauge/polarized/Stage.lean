import Pile

/- The positive space, with those combinations left out that overlap with nothing. The operators of the first row act on it: each puts a signed point into the list and a letter into the word. -/
namespace Stage
open Swaps Ledger Mirror Weave Fused Pile

theorem factor_comm (y z : Right × Bool) : factor y z = factor z y := by
  simp only [factor, add_comm y.1.1, eq_comm]

theorem along_cons (y z : Right × Bool) (w : List (Right × Bool)) : along y (z :: w) = factor y z * along y w := by simp [along]

theorem weave_cons (y : Right × Bool) (u w : List (Right × Bool)) : weave (y :: u) w = along y w * weave u w := by simp [weave]

theorem weave_comm (u w : List (Right × Bool)) : weave u w = weave w u := by
  induction u with
  | nil =>
    induction w with
    | nil => rfl
    | cons z w ih => rw [weave_cons, ← ih]; simp [along, weave]
  | cons y u ih =>
    rw [weave_cons, ih]
    clear ih
    induction w with
    | nil => simp [along, weave]
    | cons z w ih => rw [weave_cons, weave_cons, along_cons, along_cons, ← ih, factor_comm]; ring

/-- Combinations of labels. -/
abbrev Marks := Label →₀ ℂ

/-- The overlap of combinations of labels, linear in both. -/
noncomputable def big : Marks →ₗ[ℂ] Marks →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun l => Finsupp.linearCombination ℂ (overlap l)

/-- A single label. -/
noncomputable def mark (l : Label) : Marks := Finsupp.single l 1

theorem big_mark (l m : Label) : big (mark l) (mark m) = overlap l m := by simp [big, mark]

/-- Two linear maps that agree on labels are equal. -/
theorem marks_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : Marks →ₗ[ℂ] M} (h : ∀ l, f (mark l) = g (mark l)) : f = g :=
  Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l)

theorem overlap_comm (l m : Label) : overlap l m = overlap m l := by rw [overlap, overlap, weave_comm, both]

theorem big_comm (x y : Marks) : big x y = big y x := by
  have : big = big.flip := marks_ext fun l => marks_ext fun m => by rw [LinearMap.flip_apply, big_mark, big_mark, overlap_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun this x) y

/-- Combinations that overlap with nothing. -/
def blanks : Submodule ℂ Marks where
  carrier := {x | ∀ t, big t x = 0}
  add_mem' hx hy t := by rw [map_add, hx t, hy t, add_zero]
  zero_mem' t := map_zero _
  smul_mem' k x h t := by rw [map_smul, h t, smul_zero]

/-- Put a list in front of the words. -/
noncomputable def embed (e : List (Right × Bool)) : States Wide →ₗ[ℂ] Marks := Finsupp.lmapDomain ℂ ℂ fun w => (e, w)

theorem embed_word (e : List (Right × Bool)) (w : Word Wide) : embed e (word w) = mark (e, w) := by simp [embed, word, mark, Finsupp.mapDomain_single]

theorem big_embed (e d : List (Right × Bool)) (s t : States Wide) : big (embed e s) (embed d t) = weave e d * pair Subtype.val s t := by
  have : (big ∘ₗ embed e).compl₂ (embed d) = weave e d • pair Subtype.val := agree fun u => agree fun w => by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, embed_word, big_mark, overlap, LinearMap.smul_apply, smul_eq_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun this s) t

theorem embed_null (e : List (Right × Bool)) {x : States Wide} (h : x ∈ nulls) : embed e x ∈ blanks := fun t => by
  have : big.flip (embed e x) = 0 := marks_ext fun l => by
    rw [LinearMap.flip_apply, ← embed_word, big_embed, h, mul_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun this t

/-- The positive space. -/
abbrev Stand := Marks ⧸ blanks

/-- The state that a combination of labels stands for. -/
noncomputable def stand : Marks →ₗ[ℂ] Stand := blanks.mkQ

theorem stand_surjective : Function.Surjective stand := Submodule.mkQ_surjective _

/-- A list in front of a combination of words. -/
noncomputable def lift (e : List (Right × Bool)) : Wave →ₗ[ℂ] Stand := nulls.mapQ blanks (embed e) fun _ h => embed_null e h

theorem lift_wave (e : List (Right × Bool)) (s : States Wide) : lift e (wave s) = stand (embed e s) := rfl

/-- A statement about states that holds for lists in front of words and is kept by sums holds for all. -/
theorem stand_every {p : Stand → Prop} (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (one : ∀ e q, p (lift e q)) (x : Stand) : p x := by
  obtain ⟨m, rfl⟩ := stand_surjective x
  induction m using Finsupp.induction_linear with
  | zero => exact zero
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single l a =>
    have : Finsupp.single l a = embed l.1 (a • word l.2) := by rw [map_smul, embed_word]; simp [mark]
    rw [this, ← lift_wave]
    exact one _ _

/-- The overlap of words that can be seen. -/
noncomputable def couple : Wave →ₗ[ℂ] Wave →ₗ[ℂ] ℂ :=
  (nulls.liftQ (nulls.liftQ (pair Subtype.val) fun s hs => LinearMap.ext fun t => by rw [pair_comm]; exact hs t).flip fun t ht => LinearMap.ext fun q => by
    obtain ⟨s, rfl⟩ := wave_surjective q
    exact ht s).flip

theorem couple_wave (s t : States Wide) : couple (wave s) (wave t) = pair Subtype.val s t := rfl

theorem couple_add (b : Bool) (z : Wide) (q r : Wave) : couple (add b z q) r = couple q (drop b z r) := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  obtain ⟨t, rfl⟩ := wave_surjective r
  exact pair_put _ z b s t

/-- The overlap of two states. -/
noncomputable def scale : Stand →ₗ[ℂ] Stand →ₗ[ℂ] ℂ :=
  (blanks.liftQ (blanks.liftQ big fun s hs => LinearMap.ext fun t => by rw [big_comm]; exact hs t).flip fun t ht => LinearMap.ext fun q => by
    obtain ⟨s, rfl⟩ := stand_surjective q
    exact ht s).flip

theorem scale_stand (s t : Marks) : scale (stand s) (stand t) = big s t := rfl

theorem scale_lift (e d : List (Right × Bool)) (q r : Wave) : scale (lift e q) (lift d r) = weave e d * couple q r := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  obtain ⟨t, rfl⟩ := wave_surjective r
  rw [lift_wave, lift_wave, scale_stand, big_embed, couple_wave]

theorem scale_comm (x y : Stand) : scale x y = scale y x := by
  obtain ⟨s, rfl⟩ := stand_surjective x
  obtain ⟨t, rfl⟩ := stand_surjective y
  exact big_comm s t

/-- Two states that overlap in the same way with everything are equal. -/
theorem stand_ext {x y : Stand} (h : ∀ e q, scale (lift e q) x = scale (lift e q) y) : x = y := by
  have k : ∀ t, scale t x = scale t y := fun t => by
    induction t using stand_every with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
    | one e q => exact h e q
  obtain ⟨s, rfl⟩ := stand_surjective x
  obtain ⟨t, rfl⟩ := stand_surjective y
  refine (Submodule.Quotient.eq blanks).mpr fun r => ?_
  have := k (stand r)
  rw [scale_stand, scale_stand] at this
  rw [map_sub, this, sub_self]

/-- An operator of the first row on labels. -/
noncomputable def rowed (b : Bool) (z : Right) : Marks →ₗ[ℂ] Marks := Finsupp.lmapDomain ℂ ℂ fun l => ((z, true) :: l.1, (near z, b) :: l.2)

theorem rowed_embed (b : Bool) (z : Right) (e : List (Right × Bool)) (s : States Wide) : rowed b z (embed e s) = embed ((z, true) :: e) (put (near z, b) s) := by
  refine LinearMap.congr_fun (f := rowed b z ∘ₗ embed e) (g := embed ((z, true) :: e) ∘ₗ put (near z, b)) (agree fun w => ?_) s
  simp only [LinearMap.comp_apply, embed_word, put_word]
  simp [rowed, mark, Finsupp.mapDomain_single]

/-- The operator that takes a letter of the first row away. -/
noncomputable def strike (b : Bool) (y : Right) : Marks →ₗ[ℂ] Marks := Finsupp.linearCombination ℂ fun l => along (y, true) l.1 • embed l.1 (take Subtype.val b y.1 (word l.2))

theorem strike_embed (b : Bool) (y : Right) (e : List (Right × Bool)) (s : States Wide) : strike b y (embed e s) = along (y, true) e • embed e (take Subtype.val b y.1 s) := by
  refine LinearMap.congr_fun (f := strike b y ∘ₗ embed e) (g := along (y, true) e • (embed e ∘ₗ take Subtype.val b y.1)) (agree fun w => ?_) s
  simp only [LinearMap.comp_apply, embed_word, LinearMap.smul_apply]
  simp [strike, mark]

theorem big_rowed (b : Bool) (y : Right) (s t : Marks) : big (rowed b y s) t = big s (strike b y t) := by
  have : big ∘ₗ rowed b y = big.compl₂ (strike b y) := marks_ext fun l => marks_ext fun m => by
    obtain ⟨e, u⟩ := l
    obtain ⟨d, w⟩ := m
    rw [LinearMap.compl₂_apply, LinearMap.comp_apply, ← embed_word, ← embed_word, rowed_embed, strike_embed, map_smul, big_embed, big_embed, weave_cons, pair_put, smul_eq_mul, mul_assoc]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun this s) t

/-- The operators of the first row. -/
noncomputable def row (b : Bool) (z : Right) : Stand →ₗ[ℂ] Stand := blanks.mapQ blanks (rowed b z) fun x h t => by rw [big_comm, big_rowed, big_comm]; exact h _

/-- The operators that take letters of the first row away. -/
noncomputable def unrow (b : Bool) (y : Right) : Stand →ₗ[ℂ] Stand := blanks.mapQ blanks (strike b y) fun x h t => by rw [← big_rowed]; exact h _

theorem row_lift (b : Bool) (z : Right) (e : List (Right × Bool)) (q : Wave) : row b z (lift e q) = lift ((z, true) :: e) (add b (near z) q) := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  exact congrArg stand (rowed_embed b z e s)

theorem unrow_lift (b : Bool) (y : Right) (e : List (Right × Bool)) (q : Wave) : unrow b y (lift e q) = along (y, true) e • lift e (drop b (near y) q) := by
  obtain ⟨s, rfl⟩ := wave_surjective q
  exact (congrArg stand (strike_embed b y e s)).trans (map_smul stand _ _)

theorem scale_row (b : Bool) (z : Right) (x y : Stand) : scale (row b z x) y = scale x (unrow b z y) := by
  obtain ⟨s, rfl⟩ := stand_surjective x
  obtain ⟨t, rfl⟩ := stand_surjective y
  exact big_rowed b z s t

/-- The order of the points in the list does not matter. -/
theorem lift_perm {e d : List (Right × Bool)} (h : e.Perm d) (q : Wave) : lift e q = lift d q := stand_ext fun c r => by
  rw [scale_lift, scale_lift, weave_comm c e, weave_comm c d, weave, weave, (h.map _).prod_eq]

/-- A point with both signs does not matter. -/
theorem lift_cancel (p : Right) (e : List (Right × Bool)) (q : Wave) : lift ((p, true) :: (p, false) :: e) q = lift e q := stand_ext fun c r => by
  have : ∀ y : Right × Bool, factor y (p, true) * factor y (p, false) = 1 := fun y => by
    have a := sum_ne y.1 p
    have b := sum_ne' y.1 p
    cases h : y.2 <;> simp [factor, h] <;> field_simp
  have : ∀ y : Right × Bool, along y ((p, true) :: (p, false) :: e) = along y e := fun y => by rw [along_cons, along_cons, ← mul_assoc, this, one_mul]
  rw [scale_lift, scale_lift, weave, weave]
  simp only [this]

#print axioms factor_comm
#print axioms along_cons
#print axioms weave_cons
#print axioms weave_comm
#print axioms big_mark
#print axioms marks_ext
#print axioms overlap_comm
#print axioms big_comm
#print axioms embed_word
#print axioms big_embed
#print axioms embed_null
#print axioms stand_surjective
#print axioms lift_wave
#print axioms stand_every
#print axioms couple_wave
#print axioms couple_add
#print axioms scale_stand
#print axioms scale_lift
#print axioms scale_comm
#print axioms stand_ext
#print axioms rowed_embed
#print axioms strike_embed
#print axioms big_rowed
#print axioms row_lift
#print axioms unrow_lift
#print axioms scale_row
#print axioms lift_perm
#print axioms lift_cancel
end Stage
