import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort

/- **Many places with a clock each, neighbours that act on each other, and one equation without time for each place.**

In `Nojoint` a size and a field at each place of a lattice leave no state at all, if neighbours act on each other as in relativity. Here is a kind of world, without gravity, in which there is one equation without time for each place, neighbours act on each other, and the equations fit together. Each place has matter and a clock. There are finitely many events. An event happens at some places, for example at two neighbours, and does a unitary step to the matter there. The steps can be chosen freely. Only steps without a common place have to commute. The clock at a place counts the events there.

A state has one state `Ψ s` of the matter for each setting of the clocks, and a setting is a set `s` of events that have happened. It fits (`Fits`) if it contains, with each event, the earlier events that have a place in common with it. If each event has a place, the clocks together tell `s` (`told`).

**What is given.** The events, which of two events with a common place comes first, and the steps. So an order at each place is put in, as the marks of a clock are. What is not given is how the matter changes from mark to mark, and how the marks of different places belong together.

**What is proved.**
1. `energy w x` is the energy of the place `x`. It is symmetric (`energy_self`), and half the sum of the squares of the errors of all steps at `x` (`energy_errors`). The equation without time of the place `x` is `energy w x Ψ = 0`. It says exactly that each event at `x` does its step (`equation`). On settings that fit, an event reads only the clocks at its own places (`next_local`). So the energy of a place reads this place and those that share an event with it.
2. `there_is`, `one_history`: if each event has a place, the equations of all places fit together. For each start `y` of the matter there is a state that obeys all of them, and on the settings that fit it is the only one. It is the start after the steps of the events that the clocks count.
3. `time_of_place`, `clock_alone`: every answer about the matter at `x` depends only on what the clock at `x` shows, among the settings that fit. What the other clocks show makes no difference, so one need not read them. Here a question is about the matter at `x` if it commutes with all steps at other places.
4. `happens`, `shows_next`: each event happens between two marks of the clocks at its places, and no other clock moves.
5. `cone`: a change of the matter at the place `z` at the start is not noticed at `x`, as long as the clock at `x` shows a mark that it can also show before any event at `z`. So news from `z` comes to `x` only through events, one after the other. `Instanceclocks.news` shows when it arrives.
6. `near_history`: if each event has a place, and twice the energy of each place is at most `ε²`, then after `n` events the state differs by at most `n ε` from the start after the steps. This says something if `n ε` is small against the length of `Ψ ∅`. If there are many settings, this length is a small part of the length of the state.

**Why the equations fit together.** The energy of each place is a sum of squares, and the order of events with a common place is given. So all equations together say the same as one equation, that the sum of the energies is zero (`single`). The energies in relativity have both signs, and no order is given there. So this is no answer to `Nojoint`. It shows that time at each place, equations for each place, and neighbours that act on each other do not exclude each other.

**What was known.** Breuckmann and Terhal (2014) use these states for quantum computers, with a clock for each place. They have the energies, the settings that fit, and the single state for each start. They also have a unitary map that depends on the setting of the clocks and turns the state into one in which nothing happens. It mixes the places, so it does not take away that news goes from place to place. Markopoulou's quantum causal histories (2000) have the same order of events with steps between them. The rule `Follows` is a version in finite steps of the equation of Tomonaga and Schwinger for a field on any slice of space. Steps without a common place commute there too.

**What this does not show.** This is not relativity, and there is no gravity in it. Distances and a speed are not defined: an event can have any places. There are finitely many events. All settings that fit have the same weight (`same_weight`). On settings that do not fit the equations say nothing. The numbers of the events also give a common order, but nothing in the state shows it. -/
namespace Manyclocks
open scoped InnerProductSpace
open Finset

/-- **Places that act on each other.** There are `N` events. The event `e` happens at the places `spot e` and does the unitary step `act e` to the matter there. Steps without a common place commute. The numbers of the events only say which of two events with a common place comes first. -/
structure Web (X : Type*) (Y : Type*) [DecidableEq X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (N : ℕ) where
  spot : Fin N → Finset X
  act : Fin N → Y ≃ₗᵢ[ℂ] Y
  apart : ∀ e f, Disjoint (spot e) (spot f) → ∀ y, act e (act f y) = act f (act e y)

variable {X : Type*} [DecidableEq X] {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {N : ℕ}

/-- What the clocks of all places can show together: a set of events that contains, with each event, the earlier events that have a place in common with it. -/
def Fits (w : Web X Y N) (s : Finset (Fin N)) : Prop := ∀ f ∈ s, ∀ e < f, ¬ Disjoint (w.spot e) (w.spot f) → e ∈ s

/-- The clock at the place `x` counts the events at this place. -/
def shows (w : Web X Y N) (x : X) (s : Finset (Fin N)) : ℕ := #{e ∈ s | x ∈ w.spot e}

/-- The event `g` can happen next. -/
def Next (w : Web X Y N) (g : Fin N) (s : Finset (Fin N)) : Prop := g ∉ s ∧ Fits w s ∧ Fits w (insert g s)

/-- The steps of the events of `s` with a number below `k`, one after the other. -/
def go (w : Web X Y N) (s : Finset (Fin N)) : ℕ → Y → Y
  | 0, y => y
  | k + 1, y => if h : k < N then if ⟨k, h⟩ ∈ s then w.act ⟨k, h⟩ (go w s k y) else go w s k y else go w s k y

/-- The steps of all events of `s`. -/
def run (w : Web X Y N) (s : Finset (Fin N)) (y : Y) : Y := go w s N y

/-! ### What the clocks can show -/

theorem fits_empty (w : Web X Y N) : Fits w ∅ := fun f hf => absurd hf (notMem_empty f)

theorem fits_inter {w : Web X Y N} {s t : Finset (Fin N)} (hs : Fits w s) (ht : Fits w t) : Fits w (s ∩ t) := fun f hf e ef d =>
  mem_inter.mpr ⟨hs f (mem_inter.mp hf).1 e ef d, ht f (mem_inter.mp hf).2 e ef d⟩

/-- All events below a number fit together. -/
theorem fits_below (w : Web X Y N) (g : Fin N) : Fits w {e | e < g} := fun f hf e ef _ => by
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  exact ef.trans hf

/-- **Each event happens.** There are clock marks just before it, and just after it. -/
theorem happens (w : Web X Y N) (g : Fin N) : Next w g {e | e < g} := by
  refine ⟨by simp, fits_below w g, fun f hf e ef d => ?_⟩
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hf ⊢
  rcases hf with rfl | hf
  · exact Or.inr ef
  · exact Or.inr (ef.trans hf)

/-- When an event happens, the clocks at its places go on by one, and all other clocks stay. -/
theorem shows_next {w : Web X Y N} {g : Fin N} {s : Finset (Fin N)} (n : Next w g s) (x : X) : shows w x (insert g s) = shows w x s + if x ∈ w.spot g then 1 else 0 := by
  rw [shows, shows, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun m => n.1 (mem_filter.mp m).1]
  · rfl

/-- If the clock at `x` shows the same twice, the same events have happened at `x`. -/
theorem same_events {w : Web X Y N} {s t : Finset (Fin N)} (hs : Fits w s) (ht : Fits w t) {x : X} (h : shows w x s = shows w x t) : ({e ∈ s | x ∈ w.spot e} : Finset (Fin N)) = {e ∈ t | x ∈ w.spot e} := by
  by_cases a : ({e ∈ s | x ∈ w.spot e} : Finset (Fin N)) ⊆ ({e ∈ t | x ∈ w.spot e} : Finset (Fin N))
  · exact eq_of_subset_of_card_le a h.ge
  by_cases b : ({e ∈ t | x ∈ w.spot e} : Finset (Fin N)) ⊆ ({e ∈ s | x ∈ w.spot e} : Finset (Fin N))
  · exact (eq_of_subset_of_card_le b h.le).symm
  exfalso
  obtain ⟨e, he, he'⟩ := not_subset.mp a
  obtain ⟨f, hf, hf'⟩ := not_subset.mp b
  rw [mem_filter] at he hf he' hf'
  have common : ¬ Disjoint (w.spot e) (w.spot f) := not_disjoint_iff.mpr ⟨x, he.2, hf.2⟩
  rcases lt_trichotomy e f with l | l | l
  · exact he' ⟨ht f hf.1 e l common, he.2⟩
  · subst l; exact he' hf
  · exact hf' ⟨hs e he.1 f l fun d => common d.symm, hf.2⟩

/-- **An event reads only the clocks at its own places.** If the setting fits, the event can happen next exactly if the clocks at its places show what they show just before it. -/
theorem next_local {w : Web X Y N} {g : Fin N} (some : (w.spot g).Nonempty) {s : Finset (Fin N)} (hs : Fits w s) :
    Next w g s ↔ ∀ x ∈ w.spot g, shows w x s = shows w x {e | e < g} := by
  constructor
  · intro n x hx
    unfold shows
    congr 1; ext e
    simp only [mem_filter, mem_univ, true_and, and_congr_left_iff]
    intro ex
    have nd : ¬ Disjoint (w.spot e) (w.spot g) := not_disjoint_iff.mpr ⟨x, ex, hx⟩
    constructor
    · intro es
      rcases lt_trichotomy e g with l | l | l
      · exact l
      · exact absurd (l ▸ es) n.1
      · exact absurd (hs e es g l fun d => nd d.symm) n.1
    · intro l
      exact (mem_insert.mp (n.2.2 g (mem_insert_self g s) e l nd)).resolve_left l.ne
  · intro h
    have key : ∀ e, ∀ x ∈ w.spot g, x ∈ w.spot e → (e ∈ s ↔ e < g) := fun e x hx ex => by
      have m := congrArg (e ∈ ·) (same_events hs (fits_below w g) (h x hx))
      simpa [ex] using m
    obtain ⟨x, hx⟩ := some
    refine ⟨fun m => lt_irrefl g ((key g x hx hx).mp m), hs, fun f hf e ef d => ?_⟩
    rcases mem_insert.mp hf with rfl | hf
    · obtain ⟨z, ze, zf⟩ := not_disjoint_iff.mp d
      exact mem_insert_of_mem ((key e z zf ze).mpr ef)
    · exact mem_insert_of_mem (hs f hf e ef d)

/-- The marks of all clocks together say which events have happened. -/
theorem told {w : Web X Y N} (somewhere : ∀ e, (w.spot e).Nonempty) {s t : Finset (Fin N)} (hs : Fits w s) (ht : Fits w t) (h : ∀ x, shows w x s = shows w x t) : s = t := by
  ext e
  obtain ⟨x, hx⟩ := somewhere e
  have m := congrArg (e ∈ ·) (same_events hs ht (h x))
  simpa [hx] using m

/-- The last of the events that are new can be taken away. -/
theorem take_last {w : Web X Y N} {s t : Finset (Fin N)} (hs : Fits w s) (ht : Fits w t) (st : s ⊆ t) (new : (t \ s).Nonempty) :
    ∃ g ∈ t \ s, s ⊆ t.erase g ∧ Next w g (t.erase g) ∧ insert g (t.erase g) = t := by
  refine ⟨(t \ s).max' new, max'_mem _ _, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (t \ s).max' new := ⟨_, rfl⟩
  have gm : g ∈ t \ s := hg ▸ max'_mem _ _
  have top : ∀ f ∈ t \ s, f ≤ g := fun f hf => hg ▸ le_max' _ f hf
  rw [← hg]
  rw [mem_sdiff] at gm
  have back := insert_erase gm.1
  refine ⟨fun e he => mem_erase.mpr ⟨fun h => gm.2 (h ▸ he), st he⟩, ⟨notMem_erase g t, fun f hf e ef d => ?_, by rw [back]; exact ht⟩, back⟩
  have ft := (mem_erase.mp hf).2
  refine mem_erase.mpr ⟨fun h => ?_, ht f ft e ef d⟩
  subst h
  by_cases fs : f ∈ s
  · exact gm.2 (hs f fs e ef d)
  · exact absurd (top f (mem_sdiff.mpr ⟨ft, fs⟩)) (not_le.mpr ef)

/-! ### The steps one after the other -/

theorem go_empty (w : Web X Y N) (y : Y) : ∀ k, go w ∅ k y = y
  | 0 => rfl
  | k + 1 => by simp [go, go_empty w y k]

/-- An event that can happen next can be done last. -/
theorem go_insert {w : Web X Y N} {g : Fin N} {s : Finset (Fin N)} (n : Next w g s) (y : Y) : ∀ k, go w (insert g s) k y = if (g : ℕ) < k then w.act g (go w s k y) else go w s k y
  | 0 => by simp [go]
  | k + 1 => by
    have ih := go_insert n y k
    rw [go, go]
    by_cases hk : k < N
    · rw [dif_pos hk, dif_pos hk]
      rcases lt_trichotomy (g : ℕ) k with l | l | l
      · have ne : (⟨k, hk⟩ : Fin N) ≠ g := fun h => by rw [← h] at l; exact lt_irrefl k l
        rw [if_pos (l.trans (Nat.lt_succ_self k)), ih, if_pos l]
        by_cases ks : (⟨k, hk⟩ : Fin N) ∈ s
        · rw [if_pos (mem_insert_of_mem ks), if_pos ks]
          refine w.apart _ _ ?_ _
          by_contra d
          exact n.1 (n.2.1 _ ks g l fun h => d h.symm)
        · rw [if_neg fun h => (mem_insert.mp h).elim ne ks, if_neg ks]
      · have e : (⟨k, hk⟩ : Fin N) = g := Fin.ext l.symm
        rw [e, if_pos (mem_insert_self g s), if_neg n.1, ih, if_neg l.not_lt, if_pos (by omega)]
      · have ne : (⟨k, hk⟩ : Fin N) ≠ g := fun h => by rw [← h] at l; exact lt_irrefl k l
        rw [if_neg (show ¬ (g : ℕ) < k + 1 by omega), ih, if_neg (show ¬ (g : ℕ) < k by omega)]
        by_cases ks : (⟨k, hk⟩ : Fin N) ∈ s
        · rw [if_pos (mem_insert_of_mem ks), if_pos ks]
        · rw [if_neg fun h => (mem_insert.mp h).elim ne ks, if_neg ks]
    · rw [dif_neg hk, dif_neg hk, ih]
      have := g.isLt
      rw [if_pos (by omega), if_pos (by omega)]

theorem run_empty (w : Web X Y N) (y : Y) : run w ∅ y = y := go_empty w y N

theorem run_next {w : Web X Y N} {g : Fin N} {s : Finset (Fin N)} (n : Next w g s) (y : Y) : run w (insert g s) y = w.act g (run w s y) := by
  rw [run, go_insert n, if_pos g.isLt, run]

/-! ### The states -/

/-- The state follows the steps: the matter after an event is the matter before it, after the step. -/
def Follows (w : Web X Y N) (Ψ : Finset (Fin N) → Y) : Prop := ∀ g s, Next w g s → Ψ (insert g s) = w.act g (Ψ s)

theorem run_follows (w : Web X Y N) (y : Y) : Follows w fun s => run w s y := fun _ _ n => run_next n y

/-- From any clock marks to later ones. -/
theorem later {w : Web X Y N} {P : Finset (Fin N) → Prop} {s : Finset (Fin N)} (hs : Fits w s) (start : P s) (step : ∀ g t, s ⊆ t → g ∉ s → Next w g t → P t → P (insert g t)) : ∀ t, Fits w t → s ⊆ t → P t := fun t => by
  induction t using Finset.strongInduction with
  | H t ih =>
    intro ht st
    rcases (t \ s).eq_empty_or_nonempty with z | z
    · rwa [Subset.antisymm (sdiff_eq_empty_iff_subset.mp z) st]
    · obtain ⟨g, gm, sg, n, back⟩ := take_last hs ht st z
      rw [mem_sdiff] at gm
      rw [← back]
      exact step g _ sg gm.2 n (ih _ (erase_ssubset gm.1) n.2.1 sg)

/-- **One state for each start.** A state follows the steps only if it is the start after the steps that the clocks count. -/
theorem one_history {w : Web X Y N} {Ψ : Finset (Fin N) → Y} (f : Follows w Ψ) {s : Finset (Fin N)} (hs : Fits w s) : Ψ s = run w s (Ψ ∅) :=
  later (P := fun s => Ψ s = run w s (Ψ ∅)) (fits_empty w) (run_empty w _).symm (fun g t _ _ n h => by show Ψ _ = _; rw [f g t n, h, run_next n]) s hs (empty_subset s)

/-- All marks that fit together have the same weight. -/
theorem same_weight {w : Web X Y N} {Ψ : Finset (Fin N) → Y} (f : Follows w Ψ) {s : Finset (Fin N)} (hs : Fits w s) : ‖Ψ s‖ = ‖Ψ ∅‖ :=
  later (P := fun s => ‖Ψ s‖ = ‖Ψ ∅‖) (fits_empty w) rfl (fun g t _ _ n h => by show ‖Ψ _‖ = _; rw [f g t n, LinearIsometryEquiv.norm_map, h]) s hs (empty_subset s)

/-- `B` is a question about the matter at the place `x`: the steps at other places do not touch it. -/
def At (w : Web X Y N) (x : X) (B : Y →L[ℂ] Y) : Prop := ∀ e, x ∉ w.spot e → ∀ y, B (w.act e y) = w.act e (B y)

theorem same_later {w : Web X Y N} {Ψ : Finset (Fin N) → Y} (f : Follows w Ψ) {x : X} {B : Y →L[ℂ] Y} (b : At w x B) {s t : Finset (Fin N)} (hs : Fits w s) (ht : Fits w t) (st : s ⊆ t) (none : ∀ e ∈ t, x ∈ w.spot e → e ∈ s) :
    ⟪Ψ t, B (Ψ t)⟫_ℂ = ⟪Ψ s, B (Ψ s)⟫_ℂ :=
  later (P := fun t => (∀ e ∈ t, x ∈ w.spot e → e ∈ s) → ⟪Ψ t, B (Ψ t)⟫_ℂ = ⟪Ψ s, B (Ψ s)⟫_ℂ) hs (fun _ => rfl)
    (fun g t _ gs n h none => by
      rw [f g t n, b g fun m => gs (none g (mem_insert_self g t) m), LinearIsometryEquiv.inner_map_map]
      exact h fun e he => none e (mem_insert_of_mem he)) t ht st none

/-- **Time at a place.** Every answer about the matter at the place `x` depends only on what the clock at `x` shows. What the clocks at all other places show makes no difference. -/
theorem time_of_place {w : Web X Y N} {Ψ : Finset (Fin N) → Y} (f : Follows w Ψ) {x : X} {B : Y →L[ℂ] Y} (b : At w x B) {s t : Finset (Fin N)} (hs : Fits w s) (ht : Fits w t) (same : shows w x s = shows w x t) :
    ⟪Ψ s, B (Ψ s)⟫_ℂ = ⟪Ψ t, B (Ψ t)⟫_ℂ := by
  have e := same_events hs ht same
  have both := fits_inter hs ht
  rw [same_later f b both hs inter_subset_left fun g gs gx => mem_inter.mpr ⟨gs, (mem_filter.mp (e ▸ mem_filter.mpr ⟨gs, gx⟩)).1⟩]
  exact (same_later f b both ht inter_subset_right fun g gt gx => mem_inter.mpr ⟨(mem_filter.mp (e.symm ▸ mem_filter.mpr ⟨gt, gx⟩)).1, gt⟩).symm

/-- A change of the start that the events so far and the question do not touch makes no difference. So news needs the steps in between to arrive. -/
theorem not_yet {w : Web X Y N} {V : Y ≃ₗᵢ[ℂ] Y} {B : Y →L[ℂ] Y} (b : ∀ y, B (V y) = V (B y)) {s : Finset (Fin N)} (hs : Fits w s) (far : ∀ e ∈ s, ∀ y, w.act e (V y) = V (w.act e y)) (y : Y) :
    ⟪run w s (V y), B (run w s (V y))⟫_ℂ = ⟪run w s y, B (run w s y)⟫_ℂ := by
  have c : run w s (V y) = V (run w s y) :=
    later (P := fun s => (∀ e ∈ s, ∀ y, w.act e (V y) = V (w.act e y)) → run w s (V y) = V (run w s y)) (fits_empty w) (fun _ => by rw [run_empty, run_empty])
      (fun g t _ _ n h far => by rw [run_next n, run_next n, h fun e he => far e (mem_insert_of_mem he), far g (mem_insert_self g t)]) s hs (empty_subset s) far
  rw [c, b, LinearIsometryEquiv.inner_map_map]

/-- **News comes only through events.** A change `V` of the start at the place `z` is not noticed at `x`, if the clock at `x` shows the same in some setting `t` before any event at `z`. -/
theorem cone {w : Web X Y N} {x z : X} {V : Y ≃ₗᵢ[ℂ] Y} {B : Y →L[ℂ] Y} (b : At w x B) (bV : ∀ y, B (V y) = V (B y))
    (v : ∀ e, z ∉ w.spot e → ∀ y, w.act e (V y) = V (w.act e y)) {s t : Finset (Fin N)} (hs : Fits w s) (ht : Fits w t)
    (same : shows w x s = shows w x t) (none : ∀ e ∈ t, z ∉ w.spot e) (y : Y) :
    ⟪run w s (V y), B (run w s (V y))⟫_ℂ = ⟪run w s y, B (run w s y)⟫_ℂ := by
  rw [time_of_place (run_follows w (V y)) b hs ht same, time_of_place (run_follows w y) b hs ht same]
  exact not_yet bV ht (fun e he => v e (none e he)) y

open Classical in
/-- **One can read the clock at `x` alone.** Add up the answers over all settings in which it shows one mark. Each of them gives the same answer. -/
theorem clock_alone {w : Web X Y N} {Ψ : Finset (Fin N) → Y} (f : Follows w Ψ) {x : X} {B : Y →L[ℂ] Y} (b : At w x B) {t : Finset (Fin N)} (ht : Fits w t) :
    ∑ s ∈ univ.filter (fun s => Fits w s ∧ shows w x s = shows w x t), ⟪Ψ s, B (Ψ s)⟫_ℂ = #(univ.filter fun s => Fits w s ∧ shows w x s = shows w x t) * ⟪Ψ t, B (Ψ t)⟫_ℂ := by
  rw [sum_congr rfl fun s hs => time_of_place f b (mem_filter.mp hs).2.1 ht (mem_filter.mp hs).2.2, sum_const, nsmul_eq_mul]

/-! ### One equation without time for each place -/

/-- The states of all clocks and the matter: a state of the matter for each set of events. -/
abbrev Clocks (Y : Type*) [NormedAddCommGroup Y] (N : ℕ) := PiLp 2 fun _ : Finset (Fin N) => Y

/-- The matter beside the set of events `s`. -/
def part (s : Finset (Fin N)) : (Finset (Fin N) → Y) →L[ℂ] Y := ContinuousLinearMap.proj s

open Classical in
/-- The energy of the event `g`. It compares the matter after the event with the matter before it, after the step. -/
noncomputable def event (w : Web X Y N) (g : Fin N) : Clocks Y N →L[ℂ] Clocks Y N :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Finset (Fin N) => Y).symm : (Finset (Fin N) → Y) →L[ℂ] Clocks Y N) ∘L
    (ContinuousLinearMap.pi fun s => (2⁻¹ : ℂ) •
      ((if g ∈ s ∧ Next w g (s.erase g) then part s - ((w.act g).toContinuousLinearEquiv : Y →L[ℂ] Y) ∘L part (s.erase g) else 0) +
        if Next w g s then part s - ((w.act g).symm.toContinuousLinearEquiv : Y →L[ℂ] Y) ∘L part (insert g s) else 0)) ∘L
    ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Finset (Fin N) => Y) : Clocks Y N →L[ℂ] (Finset (Fin N) → Y))

open Classical in
theorem event_at (w : Web X Y N) (g : Fin N) (Ψ : Clocks Y N) (s : Finset (Fin N)) :
    event w g Ψ s = (2⁻¹ : ℂ) • ((if g ∈ s ∧ Next w g (s.erase g) then Ψ s - w.act g (Ψ (s.erase g)) else 0) + if Next w g s then Ψ s - (w.act g).symm (Ψ (insert g s)) else 0) := by
  show ((2⁻¹ : ℂ) • ((if g ∈ s ∧ Next w g (s.erase g) then part s - ((w.act g).toContinuousLinearEquiv : Y →L[ℂ] Y) ∘L part (s.erase g) else 0) +
    if Next w g s then part s - ((w.act g).symm.toContinuousLinearEquiv : Y →L[ℂ] Y) ∘L part (insert g s) else 0) : (Finset (Fin N) → Y) →L[ℂ] Y) (fun s => Ψ s) = _
  split_ifs <;> rfl

open Classical in
/-- The energy of an event, asked in two states. -/
theorem event_form (w : Web X Y N) (g : Fin N) (Φ Ψ : Clocks Y N) :
    ⟪Φ, event w g Ψ⟫_ℂ = 2⁻¹ * ∑ s ∈ univ.filter (Next w g), ⟪Φ (insert g s) - w.act g (Φ s), Ψ (insert g s) - w.act g (Ψ s)⟫_ℂ := by
  have moved : ∑ s ∈ univ.filter (fun s => g ∈ s ∧ Next w g (s.erase g)), ⟪Φ s, Ψ s - w.act g (Ψ (s.erase g))⟫_ℂ = ∑ s ∈ univ.filter (Next w g), ⟪Φ (insert g s), Ψ (insert g s) - w.act g (Ψ s)⟫_ℂ := by
    refine sum_nbij' (fun s => s.erase g) (fun s => insert g s) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hs.2
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact ⟨mem_insert_self g s, by rw [erase_insert hs.1]; exact hs⟩
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs; exact insert_erase hs.1
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs; exact erase_insert hs.1
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs; rw [insert_erase hs.1]
  have each : ∀ s, ⟪Φ s, event w g Ψ s⟫_ℂ = 2⁻¹ * ((if g ∈ s ∧ Next w g (s.erase g) then ⟪Φ s, Ψ s - w.act g (Ψ (s.erase g))⟫_ℂ else 0) + if Next w g s then ⟪Φ s, Ψ s - (w.act g).symm (Ψ (insert g s))⟫_ℂ else 0) := fun s => by
    rw [event_at, inner_smul_right, inner_add_right]
    congr 2 <;> split_ifs <;> simp
  rw [PiLp.inner_apply, sum_congr rfl fun s _ => each s, ← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter, moved, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have back : ⟪Φ s, (w.act g).symm (Ψ (insert g s))⟫_ℂ = ⟪w.act g (Φ s), Ψ (insert g s)⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map (w.act g), LinearIsometryEquiv.apply_symm_apply]
  rw [inner_sub_right (Φ s), back, inner_sub_left (Φ (insert g s)), inner_sub_right (w.act g (Φ s)), LinearIsometryEquiv.inner_map_map]
  ring

/-- The energy at the place `x`: the energies of the events that happen there. -/
noncomputable def energy (w : Web X Y N) (x : X) : Clocks Y N →L[ℂ] Clocks Y N := ∑ g ∈ univ.filter (fun g => x ∈ w.spot g), event w g

open Classical in
theorem energy_form (w : Web X Y N) (x : X) (Φ Ψ : Clocks Y N) :
    ⟪Φ, energy w x Ψ⟫_ℂ = ∑ g ∈ univ.filter (fun g => x ∈ w.spot g), 2⁻¹ * ∑ s ∈ univ.filter (Next w g), ⟪Φ (insert g s) - w.act g (Φ s), Ψ (insert g s) - w.act g (Ψ s)⟫_ℂ := by
  rw [energy, ContinuousLinearMap.sum_apply, inner_sum]
  exact sum_congr rfl fun g _ => event_form w g Φ Ψ

/-- The energy at a place is symmetric. -/
theorem energy_self (w : Web X Y N) (x : X) (Φ Ψ : Clocks Y N) : ⟪energy w x Φ, Ψ⟫_ℂ = ⟪Φ, energy w x Ψ⟫_ℂ := by
  classical
  rw [← inner_conj_symm, energy_form, energy_form, map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [map_mul, map_sum, map_inv₀, Complex.conj_ofNat]
  congr 1
  exact sum_congr rfl fun s _ => inner_conj_symm _ _

open Classical in
/-- The energy at a place is half the sum of the squares of all errors of the steps there. -/
theorem energy_errors (w : Web X Y N) (x : X) (Ψ : Clocks Y N) :
    (⟪Ψ, energy w x Ψ⟫_ℂ).re = ∑ g ∈ univ.filter (fun g => x ∈ w.spot g), 2⁻¹ * ∑ s ∈ univ.filter (Next w g), ‖Ψ (insert g s) - w.act g (Ψ s)‖ ^ 2 := by
  rw [energy_form, Complex.re_sum]
  refine sum_congr rfl fun g _ => ?_
  have e : (2⁻¹ : ℂ) * ∑ s ∈ univ.filter (Next w g), ⟪Ψ (insert g s) - w.act g (Ψ s), Ψ (insert g s) - w.act g (Ψ s)⟫_ℂ = ((2⁻¹ * ∑ s ∈ univ.filter (Next w g), ‖Ψ (insert g s) - w.act g (Ψ s)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    exact sum_congr rfl fun s _ => by rw [inner_self_eq_norm_sq_to_K]; rfl
  rw [e, Complex.ofReal_re]

/-- **The equation of a place.** It says exactly that each event at this place does its step. -/
theorem equation (w : Web X Y N) (x : X) (Ψ : Clocks Y N) : energy w x Ψ = 0 ↔ ∀ g, x ∈ w.spot g → ∀ s, Next w g s → Ψ (insert g s) = w.act g (Ψ s) := by
  classical
  constructor
  · intro h g gx s n
    have z := energy_errors w x Ψ
    rw [h, inner_zero_right, Complex.zero_re] at z
    have z₁ := (sum_eq_zero_iff_of_nonneg fun g _ => mul_nonneg (by norm_num) (sum_nonneg fun s _ => sq_nonneg _)).mp z.symm g (mem_filter.mpr ⟨mem_univ g, gx⟩)
    have z₂ := (sum_eq_zero_iff_of_nonneg fun s _ => by positivity).mp ((mul_eq_zero.mp z₁).resolve_left (by norm_num)) s (mem_filter.mpr ⟨mem_univ s, n⟩)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp z₂))
  · intro h
    refine ext_inner_left ℂ fun Φ => ?_
    rw [energy_form, inner_zero_right]
    refine sum_eq_zero fun g gx => ?_
    rw [sum_eq_zero fun s n => ?_, mul_zero]
    rw [h g (mem_filter.mp gx).2 s (mem_filter.mp n).2, sub_self, inner_zero_right]

/-- **The equations of all places together.** A state obeys all of them exactly if it follows the steps. -/
theorem all_equations (w : Web X Y N) (somewhere : ∀ e, (w.spot e).Nonempty) (Ψ : Clocks Y N) : (∀ x, energy w x Ψ = 0) ↔ Follows w Ψ :=
  ⟨fun h g s n => (somewhere g).elim fun x hx => (equation w x Ψ).mp (h x) g hx s n, fun f x => (equation w x Ψ).mpr fun g _ s n => f g s n⟩

/-- **There is a state for each start.** -/
theorem there_is (w : Web X Y N) (y : Y) : ∃ Ψ : Clocks Y N, (∀ x, energy w x Ψ = 0) ∧ Ψ ∅ = y ∧ (∀ s, ¬ Fits w s → Ψ s = 0) := by
  classical
  refine ⟨(PiLp.continuousLinearEquiv 2 ℂ fun _ : Finset (Fin N) => Y).symm fun s => if Fits w s then run w s y else 0, fun x => (equation w x _).mpr fun g _ s n => ?_, ?_, fun s hs => ?_⟩
  · show (if Fits w (insert g s) then run w (insert g s) y else 0) = w.act g (if Fits w s then run w s y else 0)
    rw [if_pos n.2.2, if_pos n.2.1, run_next n]
  · show (if Fits w ∅ then run w ∅ y else 0) = y
    rw [if_pos (fits_empty w), run_empty]
  · show (if Fits w s then run w s y else 0) = 0
    rw [if_neg hs]

/-! ### If the equations hold only nearly -/

/-- One step has at most the error that the energy of its place allows. -/
theorem step_error (w : Web X Y N) (x : X) (Ψ : Clocks Y N) {g : Fin N} (gx : x ∈ w.spot g) {s : Finset (Fin N)} (n : Next w g s) : ‖Ψ (insert g s) - w.act g (Ψ s)‖ ^ 2 ≤ 2 * (⟪Ψ, energy w x Ψ⟫_ℂ).re := by
  classical
  have one := single_le_sum (f := fun s => ‖Ψ (insert g s) - w.act g (Ψ s)‖ ^ 2) (fun s _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ s, n⟩)
  have two := single_le_sum (f := fun g => 2⁻¹ * ∑ s ∈ univ.filter (Next w g), ‖Ψ (insert g s) - w.act g (Ψ s)‖ ^ 2) (s := univ.filter fun g => x ∈ w.spot g) (fun g _ => mul_nonneg (by norm_num) (sum_nonneg fun s _ => sq_nonneg _)) (mem_filter.mpr ⟨mem_univ g, gx⟩)
  rw [energy_errors]
  linarith

/-- All equations together say the same as one: the sum of the energies of all places is zero. -/
theorem single [Fintype X] (w : Web X Y N) (Ψ : Clocks Y N) : (∑ x, energy w x) Ψ = 0 ↔ ∀ x, energy w x Ψ = 0 := by
  classical
  constructor
  · intro h x
    have z : ∑ x, (⟪Ψ, energy w x Ψ⟫_ℂ).re = 0 := by
      rw [← Complex.re_sum, ← inner_sum, ← ContinuousLinearMap.sum_apply, h, inner_zero_right]; rfl
    have p : ∀ x ∈ univ, 0 ≤ (⟪Ψ, energy w x Ψ⟫_ℂ).re := fun x _ => by
      rw [energy_errors]; exact sum_nonneg fun g _ => mul_nonneg (by norm_num) (sum_nonneg fun s _ => sq_nonneg _)
    have zx := (sum_eq_zero_iff_of_nonneg p).mp z x (mem_univ x)
    refine (equation w x Ψ).mpr fun g gx s n => ?_
    have e := step_error w x Ψ gx n
    rw [zx, mul_zero] at e
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm e (sq_nonneg _))))
  · intro h; rw [ContinuousLinearMap.sum_apply]; exact sum_eq_zero fun x _ => h x

/-- **If the energies of all places are nearly zero, the state follows the steps nearly.** Nothing else is asked of the state. -/
theorem near_history (w : Web X Y N) (somewhere : ∀ e, (w.spot e).Nonempty) (Ψ : Clocks Y N) {ε : ℝ} (ε0 : 0 ≤ ε) (small : ∀ x, 2 * (⟪Ψ, energy w x Ψ⟫_ℂ).re ≤ ε ^ 2) {s : Finset (Fin N)} (hs : Fits w s) : ‖Ψ s - run w s (Ψ ∅)‖ ≤ #s * ε :=
  later (P := fun s => ‖Ψ s - run w s (Ψ ∅)‖ ≤ #s * ε) (fits_empty w) (by show ‖Ψ ∅ - run w ∅ (Ψ ∅)‖ ≤ _; rw [run_empty, sub_self, norm_zero]; positivity)
    (fun g t _ _ n h => by
      obtain ⟨x, gx⟩ := somewhere g
      have e : ‖Ψ (insert g t) - w.act g (Ψ t)‖ ≤ ε := le_of_sq_le_sq ((step_error w x Ψ gx n).trans (small x)) ε0
      show ‖Ψ (insert g t) - run w (insert g t) (Ψ ∅)‖ ≤ #(insert g t) * ε
      rw [run_next n, card_insert_of_notMem n.1]
      calc _ = ‖(Ψ (insert g t) - w.act g (Ψ t)) + w.act g (Ψ t - run w t (Ψ ∅))‖ := by rw [map_sub]; congr 1; abel
        _ ≤ ε + #t * ε := (norm_add_le _ _).trans (add_le_add e (by rw [LinearIsometryEquiv.norm_map]; exact h))
        _ = _ := by push_cast; ring) s hs (empty_subset s)

#print axioms fits_empty
#print axioms fits_inter
#print axioms fits_below
#print axioms happens
#print axioms shows_next
#print axioms same_events
#print axioms next_local
#print axioms told
#print axioms take_last
#print axioms go_empty
#print axioms go_insert
#print axioms run_empty
#print axioms run_next
#print axioms run_follows
#print axioms later
#print axioms one_history
#print axioms same_weight
#print axioms same_later
#print axioms time_of_place
#print axioms not_yet
#print axioms cone
#print axioms clock_alone
#print axioms event_at
#print axioms event_form
#print axioms energy_form
#print axioms energy_self
#print axioms energy_errors
#print axioms equation
#print axioms all_equations
#print axioms there_is
#print axioms step_error
#print axioms single
#print axioms near_history
end Manyclocks
