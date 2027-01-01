import Likeours

/- **One whole history, from one end of a range of sizes to the other.**

`Fieldhistories.reaches` follows a history from a start until the size of space leaves a range. Here the history before the start is added.

**What is proved.**
1. `join`: a history that goes on from a start, and the history with the opposite momentum from the same start, make one history through the start: the second one is run backward. The moment of the start is zero, and the moments before it are negative (`Course`).
2. `whole`: in a universe with one size this history goes from one end of the range of sizes to the other. Space grows at all moments or shrinks at all moments (`Crosses`).
3. `each_size`: each size in the range belongs to exactly one moment of this history. So a moment and a size belong together.
4. `crossing_time`: the history needs at most a time that is the same for all starts.
5. `friedmann_whole`: in a universe like ours Friedmann's equation says how the size changes with the moment, along the whole history.

**What this does not show.** Quantum states do not appear here. Nothing is said about the history outside of the range of sizes. In `friedmann_whole` the amount `d` comes from Hamilton's rule, which is true at the start only up to `δ`. -/
namespace Wholehistory
open Set Topology Function Historywave Movingwave Anylaw Anyhistory Anylapse Mostgood Everyfield Familypackets Fieldhistories Likeours

/-! ### Two halves make one -/

/-- `f` from the moment zero on, and `g` run backward before. -/
noncomputable def glue {X : Type*} (f g : ℝ → X) (s : ℝ) : X := if 0 ≤ s then f s else g (-s)

theorem glue_after {X : Type*} (f g : ℝ → X) {s : ℝ} (hs : 0 ≤ s) : glue f g s = f s := if_pos hs

theorem glue_before {X : Type*} {f g : ℝ → X} (e : f 0 = g 0) {s : ℝ} (hs : 0 ≤ s) : glue f g (-s) = g s := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, neg_zero, glue_after f g le_rfl, e]
  · rw [glue, if_neg (by linarith), neg_neg]

/-- The slope of the joined function, also at the moment zero. -/
theorem glue_slope {f g : ℝ → ℝ} (e : f 0 = g 0) {s d : ℝ} (h₁ : 0 ≤ s → HasDerivAt f d s) (h₂ : s ≤ 0 → HasDerivAt g (-d) (-s)) : HasDerivAt (glue f g) d s := by
  have after : 0 ≤ s → HasDerivWithinAt (glue f g) d (Ici 0) s := fun h => (h₁ h).hasDerivWithinAt.congr (fun x hx => glue_after f g hx) (glue_after f g h)
  have before : s ≤ 0 → HasDerivWithinAt (glue f g) d (Iic 0) s := fun h => by
    have k : HasDerivAt (fun x => g (-x)) d s := ((h₂ h).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
    have same : ∀ x ≤ 0, glue f g x = g (-x) := fun x hx => by simpa using glue_before e (neg_nonneg.mpr hx)
    exact k.hasDerivWithinAt.congr same (same s h)
  rcases lt_trichotomy s 0 with h | h | h
  · exact (before h.le).hasDerivAt (Iic_mem_nhds h)
  · have u := (before h.le).union (after h.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at u
  · exact (after h.le).hasDerivAt (Ici_mem_nhds h)

section Any
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A history from the moment `a` to the moment `b`.** -/
def Course (L : Law ι W) (a b : ℝ) (q p : ℝ → ι → ℝ) : Prop := Motion L (b - a) (fun s => q (a + s)) fun s => p (a + s)

/-- **Two halves of a history make one.** In the law `L` a history can be run backward: with the opposite momentum the speed is the opposite one, and Hamilton's function is the same. `q₁` goes on from a start for the time `t`. `q₂` goes on from the same place with the opposite momentum for the time `u`. Then `q₂` run backward and `q₁` make one history from the moment `-u` to the moment `t`. -/
theorem join {L : Law ι W} (back : ∀ p q i, speed L (-p) q i = -speed L p q i) (same : ∀ p, ham L (-p) = ham L p) {t u : ℝ} {q₁ p₁ q₂ p₂ : ℝ → ι → ℝ} (y₁ : Motion L t q₁ p₁) (y₂ : Motion L u q₂ p₂) (q0 : q₁ 0 = q₂ 0) (p0 : p₁ 0 = -p₂ 0) :
    Course L (-u) t (glue q₁ q₂) (glue p₁ fun s => -p₂ s) := by
  have at_ : ∀ {f g : ℝ → ι → ℝ} (i : ι) (s : ℝ), glue f g s i = glue (fun s => f s i) (fun s => g s i) s := fun i s => by unfold glue; split_ifs <;> rfl
  have one : ∀ s ∈ Icc 0 (t - -u), 0 ≤ -u + s → -u + s ∈ Icc 0 t := fun s hs h => ⟨h, by linarith [hs.2]⟩
  have two : ∀ s ∈ Icc 0 (t - -u), -u + s ≤ 0 → -(-u + s) ∈ Icc 0 u := fun s hs h => ⟨by linarith, by linarith [hs.1]⟩
  have pre : ∀ r ≤ 0, glue q₁ q₂ r = q₂ (-r) ∧ glue p₁ (fun s => -p₂ s) r = -p₂ (-r) := fun r hr => by
    have a := glue_before q0 (neg_nonneg.mpr hr)
    have b := glue_before (f := p₁) (g := fun s => -p₂ s) p0 (neg_nonneg.mpr hr)
    rw [neg_neg] at a b
    exact ⟨a, b⟩
  refine ⟨fun s hs i => ?_, fun s hs i => ?_⟩
  · refine HasDerivAt.comp_const_add (f := fun r => glue q₁ q₂ r i) (-u) s ?_
    simp only [at_]
    refine glue_slope (congrFun q0 i) (fun h => ?_) fun h => ?_
    · rw [glue_after _ _ h, glue_after _ _ h]
      exact y₁.goes _ (one s hs h) i
    · rw [(pre _ h).1, (pre _ h).2, back, neg_neg]
      exact y₂.goes _ (two s hs h) i
  · refine HasDerivAt.comp_const_add (f := fun r => glue p₁ (fun s => -p₂ s) r i) (-u) s ?_
    simp only [at_]
    refine glue_slope (congrFun p0 i) (fun h => ?_) fun h => ?_
    · rw [glue_after _ _ h, glue_after _ _ h]
      exact y₁.pushed _ (one s hs h) i
    · rw [(pre _ h).1, (pre _ h).2, same]
      exact (y₂.pushed _ (two s hs h) i).neg

end Any

/-! ### A universe with one size -/

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {V N : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W}

/-- With the opposite momentum the speed is the opposite one. -/
theorem speed_back (V N : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (p q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : speed (timed V E N) (-p) q i = -speed (timed V E N) p q i := by
  have a : ∀ p, speed (timed V E N) p q i = N q * ∑ j, metric q i j * p j := fun p => by
    have b : speed (timed V E N) p q i = speed (times (law V E) N) p q i := by simp [speed, timed, total]
    rw [b, speed_times]
    show N q * (∑ j, metric q i j * p j + 0) = _
    rw [add_zero]
  rw [a, a, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, mul_neg]

/-- And Hamilton's function is the same. -/
theorem ham_back (V N : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (p : Fin (n + 1) → ℝ) : ham (timed V E N) (-p) = ham (timed V E N) p := funext fun q => by
  simp only [timed, ham_total, Fintype.sum_unique, law_ham, Pi.neg_apply, neg_sq]

/-- **A history that crosses the range of sizes.** It begins at the moment `-u` and ends at the moment `t`. At the moment zero it is at the start `z`, a place and a momentum. Its sizes stay between `α₁` and `β₁`. Either it begins at the smallest size and ends at the largest, and space grows at all moments. Or it begins at the largest size and ends at the smallest, and space shrinks at all moments. The momentum of the size keeps the sign it has at the start. -/
structure Crosses (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) (α₁ β₁ u t : ℝ) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (q p : ℝ → Fin (n + 1) → ℝ) : Prop where
  times : 0 ≤ u ∧ 0 ≤ t
  course : Course (timed V E N) (-u) t q p
  start : q 0 = z.1 ∧ p 0 = z.2
  stays : ∀ s ∈ Icc (-u) t, q s 0 ∈ Icc α₁ β₁
  keeps : ∀ s ∈ Icc (-u) t, (0 < p s 0 ↔ 0 < z.2 0) ∧ (p s 0 < 0 ↔ z.2 0 < 0)
  way : z.2 0 < 0 ∧ q (-u) 0 = α₁ ∧ q t 0 = β₁ ∧ StrictMonoOn (fun s => q s 0) (Icc (-u) t) ∨ 0 < z.2 0 ∧ q (-u) 0 = β₁ ∧ q t 0 = α₁ ∧ StrictAntiOn (fun s => q s 0) (Icc (-u) t)

/-- The speed of the size along a history from `a` to `b`. -/
theorem size_speed {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {a b : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Course (timed V E N) a b q p) {s : ℝ} (hs : s ∈ Icc a b) : HasDerivAt (fun s => q s 0) (-(N (q s) * p s 0)) s := by
  have h := (friedmann sV sE sN y (s := s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.comp_sub_const s a
  simpa using h

/-- A place in the range at which Hamilton's rule is true up to `δ` is one of `Fieldhistories.starts`. -/
theorem some_start {α₁ β₁ δ : ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hz : z.1 0 ∈ Icc α₁ β₁) (rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ) : ∃ r ρ, 0 ≤ ρ ∧ z ∈ starts V α₁ β₁ r ρ δ :=
  ⟨‖z.1‖, √(∑ i, z.2 i ^ 2), Real.sqrt_nonneg _, ⟨hz, fun x => norm_le_pi_norm z.1 x.succ⟩, (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ge, rule⟩

/-- **The whole history through a start.** One history goes on from the start `z` until the size leaves the range. Another one goes on from the same place with the opposite momentum until the size leaves the range. Then the second one run backward and the first one are one history, and it crosses the range from one end to the other. -/
theorem whole {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α₁ β₁ v C₁ C₂ δ : ℝ} (tame : Tame V N α₁ β₁ v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v)
    {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ) {t u : ℝ} (t0 : 0 ≤ t) (u0 : 0 ≤ u) {q₁ p₁ q₂ p₂ : ℝ → Fin (n + 1) → ℝ}
    (y₁ : Motion (timed V E N) t q₁ p₁) (q₁0 : q₁ 0 = z.1) (p₁0 : p₁ 0 = z.2) (stays₁ : ∀ s ∈ Icc 0 t, q₁ s 0 ∈ Icc α₁ β₁) (out₁ : q₁ t 0 = α₁ ∧ 0 < p₁ t 0 ∨ q₁ t 0 = β₁ ∧ p₁ t 0 < 0)
    (y₂ : Motion (timed V E N) u q₂ p₂) (q₂0 : q₂ 0 = z.1) (p₂0 : p₂ 0 = -z.2) (stays₂ : ∀ s ∈ Icc 0 u, q₂ s 0 ∈ Icc α₁ β₁) (out₂ : q₂ u 0 = α₁ ∧ 0 < p₂ u 0 ∨ q₂ u 0 = β₁ ∧ p₂ u 0 < 0) :
    Crosses V E N α₁ β₁ u t z (glue q₁ q₂) (glue p₁ fun s => -p₂ s) := by
  have hz : z.1 0 ∈ Icc α₁ β₁ := by have := stays₁ 0 ⟨le_rfl, t0⟩; rwa [q₁0] at this
  have rule' : |-((-z.2) 0) ^ 2 + ∑ x : Fin n, (-z.2) x.succ ^ 2 + V z.1| ≤ δ := by simpa only [Pi.neg_apply, neg_sq] using rule
  obtain ⟨r₁, ρ₁, ρ₁0, st₁⟩ := some_start hz rule
  obtain ⟨r₂, ρ₂, ρ₂0, st₂⟩ := some_start (z := (z.1, -z.2)) hz rule'
  have k₁ := fun s (hs : s ∈ Icc 0 t) => way_kept sV sE sN tame v0 few ρ₁0 y₁ stays₁ (by rw [q₁0, p₁0]; exact st₁) hs
  have k₂ := fun s (hs : s ∈ Icc 0 u) => way_kept sV sE sN tame v0 few ρ₂0 y₂ stays₂ (by rw [q₂0, p₂0]; exact st₂) hs
  rw [p₁0] at k₁
  simp only [p₂0, Pi.neg_apply, neg_pos, neg_neg_iff_pos] at k₂
  have q0 : q₁ 0 = q₂ 0 := by rw [q₁0, q₂0]
  have p0 : p₁ 0 = -p₂ 0 := by rw [p₁0, p₂0, neg_neg]
  have y := join (speed_back V N E) (ham_back V N E) y₁ y₂ q0 p0
  have cases : ∀ s ∈ Icc (-u) t, (s ∈ Icc 0 t ∧ glue q₁ q₂ s = q₁ s ∧ glue p₁ (fun s => -p₂ s) s = p₁ s) ∨ (-s ∈ Icc 0 u ∧ glue q₁ q₂ s = q₂ (-s) ∧ glue p₁ (fun s => -p₂ s) s = -p₂ (-s)) := fun s hs => by
    rcases le_total 0 s with h | h
    · exact .inl ⟨⟨h, hs.2⟩, glue_after _ _ h, glue_after _ _ h⟩
    · have a := glue_before q0 (neg_nonneg.mpr h)
      have b := glue_before (f := p₁) (g := fun s => -p₂ s) p0 (neg_nonneg.mpr h)
      rw [neg_neg] at a b
      exact .inr ⟨⟨by linarith, by linarith [hs.1]⟩, a, b⟩
  have stays : ∀ s ∈ Icc (-u) t, glue q₁ q₂ s 0 ∈ Icc α₁ β₁ := fun s hs => by
    rcases cases s hs with ⟨h, a, -⟩ | ⟨h, a, -⟩ <;> rw [a]
    · exact stays₁ s h
    · exact stays₂ _ h
  have keeps : ∀ s ∈ Icc (-u) t, (0 < glue p₁ (fun s => -p₂ s) s 0 ↔ 0 < z.2 0) ∧ (glue p₁ (fun s => -p₂ s) s 0 < 0 ↔ z.2 0 < 0) := fun s hs => by
    rcases cases s hs with ⟨h, -, b⟩ | ⟨h, -, b⟩ <;> rw [b]
    · exact k₁ s h
    · simp only [Pi.neg_apply, neg_pos, neg_neg_iff_pos]
      exact ⟨(k₂ _ h).2, (k₂ _ h).1⟩
  have cq : ContinuousOn (fun s => glue q₁ q₂ s 0) (Icc (-u) t) := fun s hs => (size_speed sV sE sN y hs).continuousAt.continuousWithinAt
  have tt : t ∈ Icc 0 t := ⟨t0, le_rfl⟩
  have uu : u ∈ Icc 0 u := ⟨u0, le_rfl⟩
  have e₁ : glue q₁ q₂ t = q₁ t := glue_after _ _ t0
  have e₂ : glue q₁ q₂ (-u) = q₂ u := glue_before q0 u0
  refine ⟨⟨u0, t0⟩, y, ⟨by rw [glue_after _ _ le_rfl, q₁0], by rw [glue_after _ _ le_rfl, p₁0]⟩, stays, keeps, ?_⟩
  rw [e₁, e₂]
  rcases (moving tame few st₁).lt_or_gt with h | h
  · refine .inl ⟨h, ?_, ?_, strictMonoOn_of_deriv_pos (convex_Icc _ _) cq fun s hs => ?_⟩
    · exact (out₂.resolve_right fun o => by linarith [(k₂ u uu).2.mp o.2]).1
    · exact (out₁.resolve_left fun o => by linarith [(k₁ t tt).1.mp o.2]).1
    · have i := interior_subset hs
      rw [(size_speed sV sE sN y i).deriv]
      have n0 := tame.pos _ (stays s i)
      refine neg_pos.mpr (mul_neg_of_pos_of_neg n0 ((keeps s i).2.mpr h))
  · refine .inr ⟨h, ?_, ?_, strictAntiOn_of_deriv_neg (convex_Icc _ _) cq fun s hs => ?_⟩
    · exact (out₂.resolve_left fun o => by linarith [(k₂ u uu).1.mp o.2]).1
    · exact (out₁.resolve_right fun o => by linarith [(k₁ t tt).2.mp o.2]).1
    · have i := interior_subset hs
      rw [(size_speed sV sE sN y i).deriv]
      have n0 := tame.pos _ (stays s i)
      refine neg_neg_of_pos (mul_pos n0 ((keeps s i).1.mpr h))

/-- **Each size of the range belongs to exactly one moment** of a history that crosses it. -/
theorem each_size {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α₁ β₁ u t : ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {q p : ℝ → Fin (n + 1) → ℝ} (y : Crosses V E N α₁ β₁ u t z q p) {a : ℝ} (ha : a ∈ Icc α₁ β₁) : ∃! s, s ∈ Icc (-u) t ∧ q s 0 = a := by
  have cq : ContinuousOn (fun s => q s 0) (Icc (-u) t) := fun s hs => (size_speed sV sE sN y.course hs).continuousAt.continuousWithinAt
  have le : -u ≤ t := by linarith [y.times.1, y.times.2]
  rcases y.way with ⟨-, e₁, e₂, mono⟩ | ⟨-, e₁, e₂, anti⟩
  · obtain ⟨s, hs, e⟩ := intermediate_value_Icc le cq (by simpa only [e₁, e₂] using ha)
    exact ⟨s, ⟨hs, e⟩, fun s' h => mono.injOn h.1 hs (h.2.trans e.symm)⟩
  · obtain ⟨s, hs, e⟩ := intermediate_value_Icc' le cq (by simpa only [e₁, e₂] using ha)
    exact ⟨s, ⟨hs, e⟩, fun s' h => anti.injOn h.1 hs (h.2.trans e.symm)⟩

/-- **The time of the whole crossing.** The size changes at least with the speed `least`. So the history needs at most the time `(β₁ - α₁) / least` from one end of the range to the other. -/
theorem crossing_time {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α₁ β₁ v C₁ C₂ δ u t : ℝ} (tame : Tame V N α₁ β₁ v C₁ C₂) (few : C₂ * δ < v) {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {q p : ℝ → Fin (n + 1) → ℝ} (y : Crosses V E N α₁ β₁ u t z q p) (rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ) : u + t ≤ (β₁ - α₁) / least N α₁ v C₂ δ := by
  have le : -u ≤ t := by linarith [y.times.1, y.times.2]
  have i0 : (0 : ℝ) ∈ Icc (-u) t := ⟨by linarith [y.times.1], y.times.2⟩
  have at0 := y.stays 0 i0
  have αβ : α₁ ≤ β₁ := at0.1.trans at0.2
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans rule
  have H0 := (friedmann sV sE sN y.course (s := u) ⟨y.times.1, by linarith [y.times.2]⟩).2
  simp only [neg_add_cancel, y.start.1, y.start.2] at H0
  have fast : ∀ s ∈ Icc (-u) t, least N α₁ v C₂ δ ≤ N (q s) * |p s 0| := fun s hs => by
    have i := y.stays s hs
    have n0 := tame.pos _ i
    have H := (friedmann sV sE sN y.course (s := s - -u) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
    have e : -u + (s - -u) = s := by ring
    simp only [e, ← H0] at H
    have a : N z.1 * (-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1) ≤ N (q s) * (C₂ * δ) := by
      have b := tame.pace _ _ at0 i
      rw [y.start.1] at b
      have c : 0 < N z.1 := by have := tame.pos _ at0; rwa [y.start.1] at this
      calc _ ≤ N z.1 * δ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans rule) c.le
        _ ≤ C₂ * N (q s) * δ := mul_le_mul_of_nonneg_right b δ0
        _ = _ := by ring
    have b := le_of_mul_le_mul_left (H.trans_le a) n0
    have c : 0 ≤ ∑ x : Fin n, p s x.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have d : N (fun _ => α₁) / C₂ ≤ N (q s) := by
      rw [div_le_iff₀ C0, mul_comm]
      exact tame.pace _ _ ⟨le_rfl, αβ⟩ i
    exact mul_le_mul d (Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; linarith [tame.low _ i]⟩) (Real.sqrt_nonneg _) n0.le
  have dq := fun s (hs : s ∈ Icc (-u) t) => size_speed sV sE sN y.course hs
  have grow := fun (σ : ℝ) (h : ∀ s ∈ Icc (-u) t, N (q s) * |p s 0| = σ * -(N (q s) * p s 0)) =>
    (convex_Icc (-u) t).mul_sub_le_image_sub_of_le_deriv (f := fun s => σ * q s 0) (C := least N α₁ v C₂ δ) (fun s hs => ((dq s hs).const_mul σ).continuousAt.continuousWithinAt) (fun s hs => ((dq s (interior_subset hs)).const_mul σ).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [((dq s (interior_subset hs)).const_mul σ).deriv, ← h s (interior_subset hs)]; exact fast s (interior_subset hs)) (-u) ⟨le_rfl, le⟩ t ⟨le, le_rfl⟩ le
  rw [le_div_iff₀ l0]
  rcases y.way with ⟨h, e₁, e₂, -⟩ | ⟨h, e₁, e₂, -⟩
  · have g := grow 1 fun s hs => by rw [abs_of_neg ((y.keeps s hs).2.mpr h)]; ring
    rw [e₁, e₂] at g
    linarith
  · have g := grow (-1) fun s hs => by rw [abs_of_pos ((y.keeps s hs).1.mpr h)]; ring
    rw [e₁, e₂] at g
    linarith

/-- **How the size changes with the moment.** In a universe like ours Friedmann's equation holds along the whole history, with one number `d` for all its moments. It acts like a small amount of matter at rest. It is at most `exp (-3 a) δ`, where `a` is the size at the start and `δ` is what Hamilton's rule is broken by there. -/
theorem friedmann_whole {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (3 : ℕ) U) (sQ : ContDiff ℝ (3 : ℕ) Q) (D L k : ℝ) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (1 : ℕ) h) {α₁ β₁ u t δ : ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {q p : ℝ → Fin (n + 1) → ℝ} (y : Crosses (ours U Q D L k) (content h) proper α₁ β₁ u t z q p) (rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + ours U Q D L k z.1| ≤ δ) :
    ∃ d : ℝ, |d| ≤ Real.exp (-(3 * z.1 0)) * δ ∧ ∀ s ∈ Icc (-u) t, ∃ v, HasDerivAt (fun s => q s 0) v s ∧ v ^ 2 = Real.exp (-(6 * q s 0)) * ∑ x : Fin n, p s x.succ ^ 2 + U (fields (q s)) + Real.exp (-(2 * q s 0)) * (Q (fields (q s)) - k) + Real.exp (-(3 * q s 0)) * (D + d) + Real.exp (-(4 * q s 0)) * L := by
  obtain ⟨d, hd, F⟩ := friedmann_ours sU sQ D L k sh y.course
  have c := (friedmann (m := 0) (ours_smooth sU sQ D L k) (content_smooth sh) proper_smooth y.course (s := u) ⟨y.times.1, by linarith [y.times.2]⟩).2
  simp only [neg_add_cancel, y.start.1, y.start.2] at c
  refine ⟨d, ?_, fun s hs => ?_⟩
  · have e : d = -(proper z.1 * (-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + ours U Q D L k z.1)) := by rw [hd, c]; rfl
    rw [e, abs_neg, abs_mul, proper, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left rule (Real.exp_pos _).le
  · obtain ⟨v, a, b⟩ := F (s - -u) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have a' := a.comp_sub_const s (-u)
    have e : -u + (s - -u) = s := by ring
    refine ⟨v, by simpa using a', ?_⟩
    simpa only [e] using b

#print axioms glue_after
#print axioms glue_before
#print axioms glue_slope
#print axioms join
#print axioms speed_back
#print axioms ham_back
#print axioms size_speed
#print axioms some_start
#print axioms whole
#print axioms each_size
#print axioms crossing_time
#print axioms friedmann_whole
end Wholehistory
