import Strike
import Twosided

/- **The metric at several instants, applied to empty space.** Each instant puts back one wave on an upright line. What other waves see of the result is given by the rule of `Trains`, and its mean values in empty space follow from the same rule alone. Genuine products with dampings and products at sharp instants are given by one formula. -/
namespace Wakes
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Metric Trains Presses Carry Strike
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ}

/-- The points of questions that hit no pole. -/
def free (Y : Fin n → Right) : Set ℂ := {z | ∀ j, (z + (Y j).1) ^ 2 - 1 ≠ 0}

theorem right_free (Y : Fin n → Right) (z : Right) : z.1 ∈ free Y := fun j => square_ne z (Y j)

/-- The metric at the instants of a list, applied to empty space. The first of the list acts last. -/
noncomputable def wakes (Y : Fin n → Right) : List (Fin n) → Row n → Acts
  | [], _ => bare
  | j :: l, B => strike (Y j) (B j).1 (B j).2 (wakes Y l B)

theorem wakes_update (Y : Fin n → Right) (l : List (Fin n)) {j : Fin n} (h : j ∉ l) (B : Row n) (x : Bool × Bool) : wakes Y l (Function.update B j x) = wakes Y l B := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h1, h2⟩ : j ≠ i ∧ j ∉ l := not_or.mp fun e => h (List.mem_cons.mpr e)
    rw [wakes, wakes, ih h2, Function.update_of_ne h1.symm]

variable {Y : Fin n → Right}

/-- **A wave passes all instants.** -/
theorem wipe_wakes (apart : ∀ i, -(Y i).1 ∈ free Y) (l : List (Fin n)) (nd : l.Nodup) : ∀ (c d : Bool) {z : ℂ} (_ : z ∈ free Y) (f : Acts →ₗ[ℂ] ℂ) (_ : ∀ u ∈ mute (free Y), f u = 0) (B : Row n),
    f (wipe c d z (wakes Y l B)) = chain (fun j => z + (Y j).1) l c d (fun B => f (wakes Y l B)) B := by
  induction l with
  | nil =>
    intro c d z hz f hf B
    rw [wakes, wipe_bare, chain, Matrix.one_apply]
    split_ifs
    · rfl
    · exact map_zero f
  | cons j l ih =>
    intro c d z hz f hf B
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    have step : ∀ (x : Bool × Bool) (c' : Bool), chain (fun i => z + (Y i).1) l c' d (fun B => f (wakes Y (j :: l) B)) (Function.update B j x) = f (strike (Y j) x.1 x.2 (wipe c' d z (wakes Y l B))) := fun x c' => by
      rw [chain_update _ l h1]
      refine Eq.trans ?_ (ih h2 c' d hz (f ∘ₗ strike (Y j) x.1 x.2) (fun u hu => hf _ (strike_mute hu (apart j) _ _)) B).symm
      refine congrArg (fun V => chain _ l c' d V B) (funext fun B' => ?_)
      show f (strike (Y j) (Function.update B' j x j).1 (Function.update B' j x j).2 (wakes Y l (Function.update B' j x))) = _
      rw [wakes_update Y l h1, Function.update_self]
      rfl
    have same := step (B j) c
    rw [Function.update_eq_self] at same
    rw [wakes, strike_law (G := free Y) (fun w hw => hw j) (B j).1 (B j).2 c d hz rfl _ f hf, ← same, ← step (c, (B j).2) (B j).1, ← step ((B j).1, c) (B j).2]
    simp only [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, site_apply, swap_apply]
    rcases B j with ⟨a, b⟩
    cases a <;> cases b <;> cases c <;> simp <;> ring

/-- **The mean values of products in empty space**, from the rule alone. Only the differences of the instants matter. -/
noncomputable def mean (θ : Fin n → ℂ) : List (Fin n) → Sheet n
  | [] => fun _ => 1
  | j :: l => fun B => chain (fun i => θ i - θ j) l (B j).1 (B j).2 (mean θ l) B

theorem mean_same {θ θ' : Fin n → ℂ} (l : List (Fin n)) (h : ∀ i ∈ l, ∀ j ∈ l, θ i - θ j = θ' i - θ' j) : mean θ l = mean θ' l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext B
    rw [mean, mean, ih fun i hi k hk => h i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk), chain_same l fun i hi => h i (List.mem_cons_of_mem _ hi) j List.mem_cons_self]

theorem close_mutes : ∀ u ∈ mute (free Y), Entries.close u = 0 := fun _ h => close_mute h

theorem close_wakes (apart : ∀ i, -(Y i).1 ∈ free Y) (l : List (Fin n)) (nd : l.Nodup) : (fun B => Entries.close (wakes Y l B)) = mean (fun j => (Y j).1) l := by
  induction l with
  | nil => exact funext fun B => close_bare
  | cons j l ih =>
    funext B
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    have e : Entries.close (strike (Y j) (B j).1 (B j).2 (wakes Y l B)) = Entries.close (wipe (B j).1 (B j).2 (-(Y j).1) (wakes Y l B)) := by
      rw [strike_apply, map_add, close_put, close_put]
      cases (B j).2 <;> simp
    rw [wakes, e, wipe_wakes apart l h2 _ _ (apart j) _ close_mutes, ih h2, mean]
    rw [chain_same l fun i _ => (by ring : -(Y j).1 + (Y i).1 = (Y i).1 - (Y j).1)]

/-- **What waves see of several instants.** -/
theorem meet_wakes (apart : ∀ i, -(Y i).1 ∈ free Y) (l : List (Fin n)) (nd : l.Nodup) (w : Word Place) : ∀ B, meet (wakes Y l B) (word w) = look l (fun j => (Y j).1) (mean (fun j => (Y j).1) l) (plain w) B := by
  induction w with
  | nil =>
    intro B
    show meet (wakes Y l B) bare = _
    rw [meet_comm, meet_bare]
    exact congrFun (close_wakes apart l nd) B
  | cons p w ih =>
    intro B
    obtain ⟨⟨z, c⟩, d⟩ := p
    rw [← put_word, meet_comm, meet_put, meet_comm]
    refine (wipe_wakes apart l nd c d (right_free Y z) (meet.flip (word w)) (fun u hu => mute_meet (right_free Y) (word w) hu) B).trans ?_
    show chain _ l c d (fun B => meet (wakes Y l B) (word w)) B = _
    rw [funext ih]
    rfl

/-- **The mean values of genuine products** with dampings of more than one unit after each instant are given by the same formula. -/
theorem genuine {ρ : Fin n → ℝ} (hρ : ∀ j, 1 < ρ j) (t : Fin n → ℝ) (l : List (Fin n)) (nd : l.Nodup) : view ρ hρ t l ⟨empty, empty_deep _⟩ = mean (clock ρ t l) l := by
  induction l with
  | nil =>
    funext B
    show ⟪empty, empty⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, empty_length]
    norm_num
  | cons j l ih =>
    funext B
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    let w : Word Place := [((spot' (hρ j) (t j), (B j).1), (B j).2)]
    have hw : ∀ p ∈ w, 1 < p.1.1.1.re := fun p hp => by
      rw [List.mem_singleton.mp hp]
      show 1 < ((ρ j : ℂ) - t j * Complex.I).re
      simpa using hρ j
    have one : press (hρ j) (t j) (B j).1 (B j).2 ⟨empty, empty_deep _⟩ = ⟨state (word w), Handing.word_deep w hw⟩ := Subtype.ext (by
      refine ext_inner_left ℂ fun v => ?_
      have e : (press (hρ j) (t j) (B j).1 (B j).2 ⟨empty, empty_deep _⟩).1 = ∑ c, create (B j).1 c (spot' (hρ j) (t j)) (slide (Evolve.ahead (ρ j) (by linarith [hρ j])) (feel (B j).2 c (t j) ⟨empty, empty_deep _⟩)) :=
        map_sum (Faithful.Deep (1 / 2)).subtype (fun c : Bool => (⟨create (B j).1 c (spot' (hρ j) (t j)) (slide (Evolve.ahead (ρ j) (by linarith [hρ j])) (feel (B j).2 c (t j) ⟨empty, empty_deep _⟩)), made_deep (hρ j) (t j) (B j).1 c _⟩ : Faithful.Deep (1 / 2))) Finset.univ
      have s : ∀ k, slide k empty = empty := fun k => move_vac k
      rw [e]
      simp only [Fintype.sum_bool, feel_empty]
      have target : (state (word w) : Waves) = create (B j).1 (B j).2 (spot' (hρ j) (t j)) empty := by
        show state (word (((spot' (hρ j) (t j), (B j).1), (B j).2) :: [])) = _
        rw [← put_word]
        rfl
      show ⟪v, _⟫_ℂ = ⟪v, (state (word w) : Waves)⟫_ℂ
      rw [target]
      cases (B j).2 <;> simp [s])
    show view ρ hρ t l (press (hρ j) (t j) (B j).1 (B j).2 ⟨empty, empty_deep _⟩) B = _
    rw [one, products l h2 w hw, ih h2, mean]
    show chain (fun i => (spot' (hρ j) (t j)).1 + clock ρ t l i) l (B j).1 (B j).2 (mean (clock ρ t l) l) B = _
    have c0 : clock ρ t (j :: l) j = t j * Complex.I := by rw [clock, if_pos rfl]
    have ci : ∀ i ∈ l, clock ρ t (j :: l) i = ρ j + clock ρ t l i := fun i hi => by rw [clock, if_neg fun e => h1 (by rwa [e] at hi)]
    rw [mean_same l (θ' := clock ρ t (j :: l)) fun i hi k hk => by rw [ci i hi, ci k hk]; ring]
    rw [chain_same l fun i hi => ?_]
    rw [c0, ci i hi]
    show (ρ j : ℂ) - t j * Complex.I + clock ρ t l i = _
    ring

#print axioms right_free
#print axioms wakes_update
#print axioms wipe_wakes
#print axioms mean_same
#print axioms close_mutes
#print axioms close_wakes
#print axioms meet_wakes
#print axioms genuine
end Wakes
