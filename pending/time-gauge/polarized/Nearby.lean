import Reduced

/- **No state of the theory has a negative length.** The points of a word can be moved to different heights by arbitrarily small amounts, and the lengths change continuously. -/
namespace Nearby
open Swaps Mirror Weave Entries Conjugate Reduced
open scoped ComplexConjugate
open Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-- States that depend continuously on a number, or on a point of any space. -/
inductive Smooth : (X → Acts) → Prop
  | bare : Smooth fun _ => bare
  | put {z : X → Right} (hz : Continuous z) (c d : Bool) {s : X → Acts} : Smooth s → Smooth fun t => put ((z t, c), d) (s t)
  | zero : Smooth fun _ => 0
  | add {r s : X → Acts} : Smooth r → Smooth s → Smooth fun t => r t + s t
  | smul {k : X → ℂ} (hk : Continuous k) {s : X → Acts} : Smooth s → Smooth fun t => k t • s t

theorem Smooth.wipe {s : X → Acts} (h : Smooth s) : ∀ (a b : Bool) {y : X → Right}, Continuous y → Smooth fun t => Entries.wipe a b (y t).1 (s t) := by
  induction h with
  | bare =>
    intro a b y _
    simp only [wipe_bare]
    split_ifs
    · exact Smooth.bare
    · exact Smooth.zero
  | @put z hz c d s _ ih =>
    intro a b y hy
    have cs : Continuous fun t => (y t).1 + (z t).1 := (continuous_subtype_val.comp hy).add (continuous_subtype_val.comp hz)
    have ne : ∀ t, ((y t).1 + (z t).1) ^ 2 - 1 ≠ 0 := fun t => Relations.square_ne _ _
    simp only [wipe_put]
    refine Smooth.smul ((cs.pow 2).sub continuous_const |>.inv₀ ne) (((Smooth.smul (cs.mul (cs.sub continuous_const)) ((ih a b hy).put hz c d)).add (Smooth.smul cs ((ih c b hy).put hz a d))).add ?_)
    split_ifs
    · simp only [Fintype.sum_bool]
      have two : ∀ m : Bool, Smooth fun t => ((y t).1 + (z t).1 - 1) • Swaps.put ((z t, c), m) (Entries.wipe a m (y t).1 (s t)) + Swaps.put ((z t, a), m) (Entries.wipe c m (y t).1 (s t)) := fun m =>
        (Smooth.smul (cs.sub continuous_const) ((ih a m hy).put hz c m)).add ((ih c m hy).put hz a m)
      exact (two true).add (two false)
    · exact Smooth.zero
  | zero => intro a b y _; simp only [map_zero]; exact Smooth.zero
  | add _ _ h h' => intro a b y hy; simp only [map_add]; exact (h a b hy).add (h' a b hy)
  | smul hk _ h => intro a b y hy; simp only [map_smul]; exact (h a b hy).smul hk

theorem Smooth.close {s : X → Acts} (h : Smooth s) : Continuous fun t => Entries.close (s t) := by
  induction h with
  | bare => exact continuous_const
  | put _ c d _ ih =>
    simp only [close_put]
    split_ifs
    · exact ih
    · exact continuous_const
  | zero => simpa only [map_zero] using continuous_const
  | add _ _ h h' => simpa only [map_add] using h.add h'
  | smul hk _ h => simpa only [map_smul, smul_eq_mul] using hk.mul h

/-- **The overlap depends continuously on the points.** -/
theorem Smooth.meet {r : X → Acts} (h : Smooth r) : ∀ {s : X → Acts}, Smooth s → Continuous fun t => Entries.meet (r t) (s t) := by
  induction h with
  | bare => intro s hs; simpa only [meet_bare] using hs.close
  | put hz c d _ ih => intro s hs; simpa only [meet_put] using ih (hs.wipe c d hz)
  | zero => intro s _; simpa only [map_zero, LinearMap.zero_apply] using continuous_const
  | add _ _ h h' => intro s hs; simpa only [map_add, LinearMap.add_apply] using (h hs).add (h' hs)
  | smul hk _ h => intro s hs; simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using hk.mul (h hs)

/-- A point raised by a height. -/
noncomputable def lifted (z : Right) (t : ℝ) : Right := ⟨z.1 + t * Complex.I, by simpa using z.2⟩

theorem lifted_continuous (z : Right) (k : ℝ) : Continuous fun t : ℝ => lifted z (t * k) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem lifted_im (z : Right) (t : ℝ) : (lifted z t).1.im = z.1.im + t := by simp [lifted]

theorem lifted_zero (z : Right) : lifted z 0 = z := Subtype.ext (by simp [lifted])

/-- A word with its points raised by different amounts. -/
noncomputable def nudge (t : ℝ) : Word Place → Word Place
  | [] => []
  | ((z, a), b) :: r => ((lifted z (t * (r.length + 1 : ℕ)), a), b) :: nudge t r

theorem nudge_zero (w : Word Place) : nudge 0 w = w := by
  induction w with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := l
    rw [nudge, ih, zero_mul, lifted_zero]

theorem nudge_smooth (w : Word Place) : Smooth fun t => word (nudge t w) := by
  induction w with
  | nil => exact Smooth.bare
  | cons l r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := l
    simp only [nudge, ← put_word]
    exact ih.put (lifted_continuous z _) a b

theorem bar_continuous : Continuous Right.bar := Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) _

theorem Smooth.bar {s : X → Acts} (h : Smooth s) : Smooth fun t => Mirror.bar facing (s t) := by
  induction h with
  | bare => simp only [bar_empty]; exact Smooth.bare
  | put hz c d _ ih => simp only [bar_put, facing]; exact ih.put (bar_continuous.comp hz) c d
  | zero => simp only [bar_zero]; exact Smooth.zero
  | add _ _ h h' => simp only [bar_add]; exact h.add h'
  | smul hk _ h => simp only [bar_smul]; exact Smooth.smul (Complex.continuous_conj.comp hk) h

/-- A combination of words with their points raised by different amounts. -/
noncomputable def moved (t : ℝ) (x : Acts) : Acts := spread (fun w => word (nudge t w)) x

theorem moved_zero (x : Acts) : moved 0 x = x := by
  have : (spread fun w : Word Place => (word (nudge 0 w) : Acts)) = LinearMap.id := agree fun w => by rw [spread_word, nudge_zero, LinearMap.id_apply]
  rw [moved, this, LinearMap.id_apply]

theorem moved_smooth (x : Acts) : Smooth fun t => moved t x := by
  induction x using every with
  | zero => simp only [moved, map_zero]; exact Smooth.zero
  | add x y hx hy => simp only [moved, map_add]; exact hx.add hy
  | mul a x hx => simp only [moved, map_smul]; exact Smooth.smul continuous_const hx
  | one w => simp only [moved, spread_word]; exact nudge_smooth w

/-- Two heights that move at different speeds are soon different. -/
theorem soon (h k : ℝ) {m n : ℝ} (ne : m ≠ n) : ∀ᶠ t in 𝓝[>] (0 : ℝ), h + t * m ≠ k + t * n := by
  by_cases e : h = k
  · filter_upwards [self_mem_nhdsWithin] with t ht q
    have : t * (m - n) = 0 := by linear_combination q - e
    exact (mul_ne_zero (ne_of_gt ht) (sub_ne_zero.mpr ne)) this
  · have c : Continuous fun t : ℝ => h + t * m - (k + t * n) := by fun_prop
    have : ∀ᶠ t in 𝓝 (0 : ℝ), h + t * m - (k + t * n) ≠ 0 := c.continuousAt.eventually_ne (by simpa using sub_ne_zero.mpr e)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht => sub_ne_zero.mp ht

theorem soon_level (w : Word Place) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (heights (nudge t w)).Nodup := by
  have far : ∀ (w : Word Place) (h : ℝ) (n : ℕ), w.length < n → ∀ᶠ t in 𝓝[>] (0 : ℝ), h + t * n ∉ heights (nudge t w) := fun w h n => by
    induction w with
    | nil => intro _; exact Eventually.of_forall fun t => by simp [nudge, heights]
    | cons l r ih =>
      obtain ⟨⟨z, a⟩, b⟩ := l
      intro len
      rw [List.length_cons] at len
      have ne : (n : ℝ) ≠ ((r.length + 1 : ℕ) : ℝ) := by exact_mod_cast len.ne'
      filter_upwards [ih (by omega), soon h z.1.im ne] with t a b m
      rcases List.mem_cons.mp m with e | e
      · exact b (e.trans (lifted_im _ _))
      · exact a e
  induction w with
  | nil => exact Eventually.of_forall fun t => by simp [nudge, heights]
  | cons l r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := l
    filter_upwards [ih, far r z.1.im (r.length + 1) (Nat.lt_succ_self _)] with t a b
    refine List.nodup_cons.mpr ⟨fun m => b ((lifted_im z _).symm ▸ m), a⟩

/-- **No state of the theory with both polarizations has a negative length.** -/
theorem nonneg (x : Acts) : 0 ≤ (meet (bar facing x) x).re := by
  classical
  have c : Continuous fun t => (meet (bar facing (moved t x)) (moved t x)).re := Complex.continuous_re.comp ((moved_smooth x).bar.meet (moved_smooth x))
  have l : Tendsto (fun t => (meet (bar facing (moved t x)) (moved t x)).re) (𝓝[>] 0) (𝓝 (meet (bar facing x) x).re) := by
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [moved_zero] using this
  refine ge_of_tendsto l ?_
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w ∈ x.support, (heights (nudge t w)).Nodup := (Filter.eventually_all_finset _).mpr fun w _ => soon_level w
  filter_upwards [e] with t ht
  refine level_pos _ fun w hw => ?_
  have : moved t x = ∑ w ∈ x.support, x w • word (nudge t w) := by simp [moved, spread, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [this] at hw
  obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hw)
  have : w = nudge t v := by
    have := Finsupp.support_smul h
    rw [word, Finsupp.mem_support_iff, Finsupp.single_apply] at this
    by_contra ne
    exact this (if_neg fun e => ne e.symm)
  exact this ▸ ht v hv

#print axioms Smooth.wipe
#print axioms Smooth.close
#print axioms Smooth.meet
#print axioms lifted_continuous
#print axioms lifted_im
#print axioms lifted_zero
#print axioms nudge_zero
#print axioms nudge_smooth
#print axioms bar_continuous
#print axioms Smooth.bar
#print axioms moved_zero
#print axioms moved_smooth
#print axioms soon
#print axioms soon_level
#print axioms nonneg
end Nearby
