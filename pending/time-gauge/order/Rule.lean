import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.RelClasses
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- When do the readings of a clock have an order?

   K is a set of readings. They are names, and nothing says which comes
   first. A world gives one invertible map V k for each reading, from the
   space of solutions to the system. The constraint knows only the
   products V l * (V k)⁻¹, its blocks between readings. H is the group of
   frames that respect whatever structure the system has. -/
namespace Order
variable {G : Type*} [Group G] (H : Subgroup G) {K : Type*}

/-- Two descriptions of one world: a permitted frame at every reading,
    and any change of basis in the space of solutions. -/
def Same (V V' : K → G) : Prop :=
  ∃ g : K → G, (∀ k, g k ∈ H) ∧ ∃ w, ∀ k, V' k = g k * V k * w

/-- **The world is its constraint.** Two worlds are the same exactly when
    permitted frames carry the blocks of one constraint to the other. -/
theorem same_iff_blocks [Nonempty K] (V V' : K → G) :
    Same H V V' ↔ ∃ g : K → G, (∀ k, g k ∈ H) ∧
      ∀ l k, V' l * (V' k)⁻¹ = g l * (V l * (V k)⁻¹) * (g k)⁻¹ := by
  constructor
  · rintro ⟨g, hg, w, e⟩
    refine ⟨g, hg, fun l k => ?_⟩
    rw [e l, e k]; group
  · rintro ⟨g, hg, e⟩
    obtain ⟨o⟩ := ‹Nonempty K›
    refine ⟨g, hg, (V o)⁻¹ * (g o)⁻¹ * V' o, fun k => ?_⟩
    have := e k o
    calc V' k = V' k * (V' o)⁻¹ * V' o := by group
      _ = _ := by rw [this]; group

/-- A rule that reads a relation between two readings off a world. It must
    give the same answer in every description, and it may not use the
    names of the readings. Nothing else is asked of it. -/
structure Rule (K : Type*) where
  rel : (K → G) → K → K → Prop
  frame : ∀ V V', Same H V V' → rel V' = rel V
  rename : ∀ (V : K → G) (σ : Equiv.Perm K) l k, rel (V ∘ σ) l k ↔ rel V (σ l) (σ k)

/-- A rule that reads a relation among three readings, such as "j lies
    between i and k". -/
structure Rule3 (K : Type*) where
  rel : (K → G) → K → K → K → Prop
  frame : ∀ V V', Same H V V' → rel V' = rel V
  rename : ∀ (V : K → G) (σ : Equiv.Perm K) i j k,
    rel (V ∘ σ) i j k ↔ rel V (σ i) (σ j) (σ k)

/-- A renaming of the readings that gives back the same world. -/
def Symmetry (V : K → G) (σ : Equiv.Perm K) : Prop := Same H V (V ∘ σ)

variable {H}

theorem Rule.fixed (R : Rule H K) {V : K → G} {σ : Equiv.Perm K} (s : Symmetry H V σ) (l k : K) :
    R.rel V (σ l) (σ k) ↔ R.rel V l k := by
  rw [← R.rename, R.frame _ _ s]

theorem Rule3.fixed (R : Rule3 H K) {V : K → G} {σ : Equiv.Perm K} (s : Symmetry H V σ)
    (i j k : K) : R.rel V (σ i) (σ j) (σ k) ↔ R.rel V i j k := by
  rw [← R.rename, R.frame _ _ s]

/-- If every block of the constraint is a permitted frame, every renaming
    of the readings is a symmetry. -/
theorem all_symmetric {V : K → G} (h : ∀ l k, V l * (V k)⁻¹ ∈ H) (σ : Equiv.Perm K) :
    Symmetry H V σ :=
  ⟨fun k => V (σ k) * (V k)⁻¹, fun k => h _ _, 1, fun k => by simp⟩

/-- **No order.** If every block is a permitted frame, no rule whatever
    tells which of two readings comes first. -/
theorem no_order [DecidableEq K] {V : K → G} (h : ∀ l k, V l * (V k)⁻¹ ∈ H) (R : Rule H K)
    (l k : K) : R.rel V l k ↔ R.rel V k l := by
  simpa using (R.fixed (all_symmetric h (Equiv.swap l k)) l k).symm

/-- **No order up to reversal either.** No rule tells which of three
    readings lies between the other two. -/
theorem no_between [DecidableEq K] {V : K → G} (h : ∀ l k, V l * (V k)⁻¹ ∈ H) (R : Rule3 H K)
    {i j k : K} (jk : j ≠ k) (ik : i ≠ k) : R.rel V i j k ↔ R.rel V j i k := by
  have := R.fixed (all_symmetric h (Equiv.swap i j)) i j k
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm] at this
  exact this.symm

/-- **An undivided system.** If every change of description is permitted,
    no world has an order, whatever its constraint is. -/
theorem undivided [DecidableEq K] (V : K → G) (R : Rule (⊤ : Subgroup G) K) (l k : K) :
    R.rel V l k ↔ R.rel V k l := no_order (fun _ _ => Subgroup.mem_top _) R l k

theorem undivided_between [DecidableEq K] (V : K → G) (R : Rule3 (⊤ : Subgroup G) K)
    {i j k : K} (jk : j ≠ k) (ik : i ≠ k) : R.rel V i j k ↔ R.rel V j i k :=
  no_between (fun _ _ => Subgroup.mem_top _) R jk ik

/-- A strict total order on a finite set has no symmetry but the identity. -/
theorem rigid_order [Finite K] (r : K → K → Prop) [IsStrictTotalOrder K r] (σ : Equiv.Perm K)
    (inv : ∀ l k, r (σ l) (σ k) ↔ r l k) : σ = 1 := by
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  have key : ∀ k, σ k = k := by
    intro k
    induction k using wf.induction with
    | _ k ih =>
      rcases trichotomous_of r (σ k) k with lt | e | gt
      · have := ih _ lt
        exact σ.injective this
      · exact e
      · have h1 : r (σ (σ.symm k)) (σ k) := by simpa using gt
        have h2 : r (σ.symm k) k := (inv _ _).mp h1
        have h3 := ih _ h2
        rw [Equiv.apply_symm_apply] at h3
        rw [← h3] at h2
        exact absurd h2 (irrefl_of r k)
  exact Equiv.ext key

/-- **The exact condition.** Some rule puts the readings of a world in
    order exactly when the world has no symmetry but the identity. -/
theorem orderable_iff [Finite K] (V : K → G) :
    (∃ R : Rule H K, IsStrictTotalOrder K (R.rel V)) ↔
      ∀ σ : Equiv.Perm K, Symmetry H V σ → σ = 1 := by
  constructor
  · rintro ⟨R, h⟩ σ s
    exact rigid_order (R.rel V) σ fun l k => R.fixed s l k
  · intro rigid
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
    have trans : ∀ {A B C : K → G}, Same H A B → Same H B C → Same H A C := by
      rintro A B C ⟨g, hg, w, a⟩ ⟨g', hg', w', b⟩
      exact ⟨fun k => g' k * g k, fun k => H.mul_mem (hg' k) (hg k), w * w', fun k => by
        rw [b, a]; group⟩
    have symm : ∀ {A B : K → G}, Same H A B → Same H B A := by
      rintro A B ⟨g, hg, w, a⟩
      exact ⟨fun k => (g k)⁻¹, fun k => H.inv_mem (hg k), w⁻¹, fun k => by rw [a]; group⟩
    have comp : ∀ {A B : K → G} (σ : Equiv.Perm K), Same H A B → Same H (A ∘ σ) (B ∘ σ) := by
      rintro A B σ ⟨g, hg, w, a⟩
      exact ⟨g ∘ σ, fun k => hg _, w, fun k => a _⟩
    refine ⟨⟨fun A l k => ∃ σ : Equiv.Perm K, Same H (V ∘ σ) A ∧ e (σ l) < e (σ k), ?_, ?_⟩, ?_⟩
    · intro A B s
      funext l k
      exact propext ⟨fun ⟨σ, a, b⟩ => ⟨σ, trans a (symm s), b⟩, fun ⟨σ, a, b⟩ => ⟨σ, trans a s, b⟩⟩
    · intro A τ l k
      constructor
      · rintro ⟨σ, a, b⟩
        refine ⟨τ.symm.trans σ, ?_, by simpa using b⟩
        have := comp τ.symm a
        have e1 : (V ∘ σ) ∘ τ.symm = V ∘ (τ.symm.trans σ) := by funext x; simp
        have e2 : (A ∘ τ) ∘ τ.symm = A := by funext x; simp
        rwa [e1, e2] at this
      · rintro ⟨σ, a, b⟩
        exact ⟨τ.trans σ, comp τ a, by simpa using b⟩
    · have key : ∀ l k, (∃ σ : Equiv.Perm K, Same H (V ∘ σ) V ∧ e (σ l) < e (σ k)) ↔ e l < e k := by
        intro l k
        constructor
        · rintro ⟨σ, a, b⟩
          have := rigid σ (symm a)
          simpa [this] using b
        · intro h
          exact ⟨1, ⟨fun _ => 1, fun _ => H.one_mem, 1, fun k => by simp⟩, by simpa using h⟩
      have eq : (fun l k => ∃ σ : Equiv.Perm K, Same H (V ∘ σ) V ∧ e (σ l) < e (σ k)) =
          fun l k => e l < e k := by funext l k; exact propext (key l k)
      show IsStrictTotalOrder K (fun l k => ∃ σ : Equiv.Perm K, Same H (V ∘ σ) V ∧ e (σ l) < e (σ k))
      rw [eq]
      exact { trichotomous := fun a b => by
                rcases lt_trichotomy (e a) (e b) with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl (e.injective h))
                · exact Or.inr (Or.inr h)
              irrefl := fun a => lt_irrefl _
              trans := fun a b c => lt_trans }

/-! A number read off one block. If it does not change when a permitted
    frame acts on either side, the comparison "j is nearer to i and to k
    than they are to each other" is a rule. -/

/-- The rule that compares three separations. -/
def nearer (H : Subgroup G) (K : Type*) (s : G → ℝ)
    (inv : ∀ a ∈ H, ∀ b ∈ H, ∀ x, s (a * x * b) = s x) : Rule3 H K where
  rel V i j k := s (V i * (V j)⁻¹) < s (V i * (V k)⁻¹) ∧ s (V j * (V k)⁻¹) < s (V i * (V k)⁻¹)
  frame := by
    rintro V V' ⟨g, hg, w, e⟩
    have key : ∀ l k, s (V' l * (V' k)⁻¹) = s (V l * (V k)⁻¹) := by
      intro l k
      have : V' l * (V' k)⁻¹ = g l * (V l * (V k)⁻¹) * (g k)⁻¹ := by rw [e, e]; group
      rw [this]
      exact inv _ (hg l) _ (H.inv_mem (hg k)) _
    funext i j k
    rw [key, key, key]
  rename := fun _ _ _ _ _ => Iff.rfl

/-- j lies strictly between i and k on the line. -/
def Btw (t : K → ℝ) (i j k : K) : Prop := (t i < t j ∧ t j < t k) ∨ (t k < t j ∧ t j < t i)

/-- On a line, "between" is "nearer to both than they are to each other". -/
theorem btw_iff (t : K → ℝ) (i j k : K) :
    Btw t i j k ↔ |t i - t j| < |t i - t k| ∧ |t j - t k| < |t i - t k| := by
  unfold Btw
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · rw [abs_of_neg (by linarith : t i - t j < 0), abs_of_neg (by linarith : t i - t k < 0),
        abs_of_neg (by linarith : t j - t k < 0)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith : 0 < t i - t j), abs_of_pos (by linarith : 0 < t i - t k),
        abs_of_pos (by linarith : 0 < t j - t k)]
      constructor <;> linarith
  · rintro ⟨a, b⟩
    rcases lt_trichotomy (t i) (t k) with h | h | h
    · left
      rw [abs_of_neg (by linarith : t i - t k < 0)] at a b
      have := abs_lt.mp a; have := abs_lt.mp b
      constructor <;> linarith
    · rw [h] at a; simp at a; exact absurd a (not_lt.mpr (abs_nonneg _))
    · right
      rw [abs_of_pos (by linarith : 0 < t i - t k)] at a b
      have := abs_lt.mp a; have := abs_lt.mp b
      constructor <;> linarith

/-- **The order is unique up to reversal.** Any two ways of placing the
    readings on a line with the same betweenness agree or are opposite. -/
theorem chronology (t s : K → ℝ) (ht : Function.Injective t) (hs : Function.Injective s)
    (same : ∀ i j k, Btw t i j k ↔ Btw s i j k) :
    (∀ i j, t i < t j → s i < s j) ∨ (∀ i j, t i < t j → s j < s i) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨a, b, ab, ba⟩, ⟨c, d, cd, dc⟩⟩ := h
  have nab : a ≠ b := by rintro rfl; exact lt_irrefl _ ab
  have ncd : c ≠ d := by rintro rfl; exact lt_irrefl _ cd
  have ba' : s b < s a := lt_of_le_of_ne ba fun e => nab (hs e).symm
  have cd' : s c < s d := lt_of_le_of_ne dc fun e => ncd (hs e)
  have up : ∀ {x y z}, t x < t y → t y < t z → (s x < s y ∧ s y < s z) ∨ (s z < s y ∧ s y < s x) :=
    fun p q => (same _ _ _).mp (Or.inl ⟨p, q⟩)
  -- the sense of any pair agrees with the sense of the pair of its extremes
  have sense : ∀ {x y z w}, t x < t y → t z < t w → s y < s x → s z < s w → False := by
    intro x y z w xy zw yx zw'
    rcases lt_trichotomy (t y) (t w) with h1 | h1 | h1
    · rcases up xy h1 with ⟨p, _⟩ | ⟨p, q⟩
      · linarith
      · rcases lt_trichotomy (t x) (t z) with h2 | h2 | h2
        · rcases up h2 zw with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · have := ht h2; subst this; linarith
        · rcases up h2 (xy.trans h1) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · have := ht h1; subst this
      rcases lt_trichotomy (t x) (t z) with h2 | h2 | h2
      · rcases up h2 zw with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · have := ht h2; subst this; linarith
      · rcases up h2 xy with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · rcases up zw h1 with ⟨_, q⟩ | ⟨_, _⟩
      · rcases lt_trichotomy (t x) (t z) with h2 | h2 | h2
        · rcases up h2 (zw.trans h1) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · have := ht h2; subst this; linarith
        · rcases up h2 xy with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · linarith
  exact sense ab cd ba' cd'

/-- **Equal ticks fix time up to origin, unit and direction.** If the
    readings are in order and successive separations are equal, the time
    of each reading is an origin plus a whole number of units. -/
theorem ticks {n : ℕ} (t : Fin (n + 2) → ℝ) (mono : StrictMono t)
    (even : ∀ k : Fin (n + 1), |t k.succ - t k.castSucc| = |t 1 - t 0|) (k : Fin (n + 2)) :
    t k = t 0 + k.val * (t 1 - t 0) := by
  have pos : 0 < t 1 - t 0 := sub_pos.mpr (mono (by simp [Fin.lt_def]))
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    have h := even k
    rw [abs_of_pos pos, abs_of_pos (sub_pos.mpr (mono k.castSucc_lt_succ))] at h
    have : t k.succ = t k.castSucc + (t 1 - t 0) := by linarith
    rw [this, ih]
    simp only [Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

/-! One solution alone. S is the set of vectors of the system, and a
    history gives one of them for each reading. -/
section History
variable {S : Type*} [MulAction G S]

/-- A rule that reads a relation between two readings off one solution. -/
structure HistoryRule (H : Subgroup G) (S : Type*) [MulAction G S] (K : Type*) where
  rel : (K → S) → K → K → Prop
  frame : ∀ (x : K → S) (g : K → G), (∀ k, g k ∈ H) → rel (fun k => g k • x k) = rel x
  rename : ∀ (x : K → S) (σ : Equiv.Perm K) l k, rel (x ∘ σ) l k ↔ rel x (σ l) (σ k)

/-- **One solution and permitted frames that join all its values.** No
    rule tells which of two readings comes first. -/
theorem history_no_order [DecidableEq K] {x : K → S} (h : ∀ l k, ∃ g ∈ H, g • x k = x l)
    (R : HistoryRule H S K) (l k : K) : R.rel x l k ↔ R.rel x k l := by
  choose g hg e using fun j => h (Equiv.swap l k j) j
  have same : x ∘ Equiv.swap l k = fun j => g j • x j := by funext j; exact (e j).symm
  have := R.rename x (Equiv.swap l k) k l
  rw [same, R.frame x g hg, Equiv.swap_apply_right, Equiv.swap_apply_left] at this
  exact this.symm

/-- The rule that sorts readings by a number no permitted frame changes. -/
def sorted (H : Subgroup G) (S : Type*) [MulAction G S] (K : Type*) (s : S → ℝ)
    (inv : ∀ g ∈ H, ∀ x, s (g • x) = s x) : HistoryRule H S K where
  rel x l k := s (x l) < s (x k)
  frame := by
    intro x g hg
    funext l k
    simp only [inv _ (hg l), inv _ (hg k)]
  rename := fun _ _ _ _ => Iff.rfl
end History

/-! The constraint itself. M is the system's space. A vector of the
    universe gives one element of M for each reading. -/
section Constraint
variable {𝕜 M : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M] [Fintype K]

/-- **The equation has no time in it.** Average the blocks over all
    readings, every pair with the same weight. A vector is left alone by
    that average exactly when it is one solution seen at every reading. -/
theorem solutions (V : K → (M ≃ₗ[𝕜] M)) (N : (Fintype.card K : 𝕜) ≠ 0) (Ψ : K → M) :
    (∀ l, Ψ l = (Fintype.card K : 𝕜)⁻¹ • ∑ k, (V l * (V k)⁻¹) (Ψ k)) ↔
      ∃ φ, ∀ k, Ψ k = V k φ := by
  constructor
  · intro h
    refine ⟨(Fintype.card K : 𝕜)⁻¹ • ∑ k, (V k)⁻¹ (Ψ k), fun l => ?_⟩
    rw [h l, map_smul, map_sum]
    rfl
  · rintro ⟨φ, h⟩ l
    have : ∀ k, (V l * (V k)⁻¹) (Ψ k) = V l φ := by
      intro k
      rw [h k, LinearEquiv.mul_apply]
      congr 1
      exact (V k).symm_apply_apply φ
    simp only [this, h l, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ N, one_smul]
end Constraint

#print axioms same_iff_blocks
#print axioms Rule.fixed
#print axioms Rule3.fixed
#print axioms all_symmetric
#print axioms no_order
#print axioms no_between
#print axioms undivided
#print axioms undivided_between
#print axioms rigid_order
#print axioms orderable_iff
#print axioms btw_iff
#print axioms chronology
#print axioms ticks
#print axioms history_no_order
#print axioms solutions
end Order
