import Clockbothways

/- **The mark zero of the clock is the moment at which space has the size at which the clock was set.**

In `Clockbothways` the clock shows `s` at the moment `s` of a history, and the moment zero is the start of the history. The size at the start is `a₀` only up to `d`. Here it is shown how far this moment is from the one at which the size is exactly `a₀`.

**What is proved.** `never_slow`: along a history that crosses the range, the size changes between any two moments at least by the time between them times `least`, a number that depends only on the range, the potential and `δ`. `zero_mark`: each such history has the size `a₀` at exactly one moment, and this moment is at most `d / least` from the mark zero. So the mark of the clock is the time since space had the size `a₀`, up to `d / least`, and this error is as small as one wants. `mark_size`: two moments at which the size differs by `x` are at most `x / least` apart.

**What this does not show.** The number `least` is small if the range of sizes is long or if the density of energy is small. All limits of `Clockbothways` stay. -/
namespace Zeromark
open scoped InnerProductSpace
open Set Anyhistory Anylapse Everyfield Fieldhistories Allthrough Likeours Wholehistory Clockbothways

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- At each moment of a history that crosses the range the size changes at least with the speed `least`. -/
theorem fast {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α₁ β₁ v C₁ C₂ δ u t : ℝ} (tame : Fieldhistories.Tame V N α₁ β₁ v C₁ C₂) (few : C₂ * δ < v) {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {q p : ℝ → Fin (n + 1) → ℝ} (y : Crosses V E N α₁ β₁ u t z q p) (rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ) {s : ℝ} (hs : s ∈ Icc (-u) t) : 0 < least N α₁ v C₂ δ ∧ least N α₁ v C₂ δ ≤ N (q s) * |p s 0| := by
  have i0 : (0 : ℝ) ∈ Icc (-u) t := ⟨by linarith [y.times.1], y.times.2⟩
  have at0 := y.stays 0 i0
  have αβ : α₁ ≤ β₁ := at0.1.trans at0.2
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans rule
  have H0 := (friedmann sV sE sN y.course (s := u) ⟨y.times.1, by linarith [y.times.2]⟩).2
  simp only [neg_add_cancel, y.start.1, y.start.2] at H0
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
  exact ⟨l0, mul_le_mul d (Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; linarith [tame.low _ i]⟩) (Real.sqrt_nonneg _) n0.le⟩

/-- **The size never changes slower than `least`.** Between two moments of a history that crosses the range it changes at least by `least` times the time between them. -/
theorem never_slow {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α₁ β₁ v C₁ C₂ δ u t : ℝ} (tame : Fieldhistories.Tame V N α₁ β₁ v C₁ C₂) (few : C₂ * δ < v) {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {q p : ℝ → Fin (n + 1) → ℝ} (y : Crosses V E N α₁ β₁ u t z q p) (rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ) {s s' : ℝ} (hs : s ∈ Icc (-u) t) (hs' : s' ∈ Icc (-u) t) :
    least N α₁ v C₂ δ * |s - s'| ≤ |q s 0 - q s' 0| := by
  wlog le : s' ≤ s generalizing s s'
  · rw [abs_sub_comm s, abs_sub_comm (q s 0)]
    exact this hs' hs (not_le.mp le).le
  have dq := fun r (hr : r ∈ Icc (-u) t) => size_speed sV sE sN y.course hr
  have grow := fun (σ : ℝ) (h : ∀ r ∈ Icc (-u) t, N (q r) * |p r 0| = σ * -(N (q r) * p r 0)) =>
    (convex_Icc (-u) t).mul_sub_le_image_sub_of_le_deriv (f := fun r => σ * q r 0) (C := least N α₁ v C₂ δ) (fun r hr => ((dq r hr).const_mul σ).continuousAt.continuousWithinAt) (fun r hr => ((dq r (interior_subset hr)).const_mul σ).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [((dq r (interior_subset hr)).const_mul σ).deriv, ← h r (interior_subset hr)]; exact (fast sV sE sN tame few y rule (interior_subset hr)).2) s' hs' s hs le
  rw [abs_of_nonneg (sub_nonneg.mpr le)]
  rcases y.way with ⟨h, -⟩ | ⟨h, -⟩
  · have g := grow 1 fun r hr => by rw [abs_of_neg ((y.keeps r hr).2.mpr h)]; ring
    linarith [le_abs_self (q s 0 - q s' 0)]
  · have g := grow (-1) fun r hr => by rw [abs_of_pos ((y.keeps r hr).1.mpr h)]; ring
    linarith [neg_abs_le (q s 0 - q s' 0)]

/-- The least speed of the size for the lapse of clocks at rest. -/
noncomputable def slowest (α₁ β₁ v δ : ℝ) : ℝ := Real.exp (-(3 * β₁)) * √(v - Real.exp (3 * (β₁ - α₁)) * δ)

theorem slowest_pos {α₁ β₁ v δ : ℝ} (few : Real.exp (3 * (β₁ - α₁)) * δ < v) : 0 < slowest α₁ β₁ v δ := mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (sub_pos.mpr few))

theorem slowest_is (α₁ β₁ v δ : ℝ) : least (proper (n := n)) α₁ v (Real.exp (3 * (β₁ - α₁))) δ = slowest α₁ β₁ v δ := by
  rw [least, proper, ← Real.exp_sub, slowest]
  congr 2
  ring

/-- Two moments of a history at which the size differs by `x` are at most `x / slowest` apart. -/
theorem mark_size {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (0 + 3 : ℕ) V) {H : W →L[ℂ] W} {α₁ β₁ v C₁ δ u t : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α₁ β₁ → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α₁ β₁ → |Historywave.hill V q 0| ≤ C₁ * V q) (few : Real.exp (3 * (β₁ - α₁)) * δ < v)
    {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {q p : ℝ → Fin (n + 1) → ℝ} (y : Crosses V (content fun _ => H) proper α₁ β₁ u t z q p) (rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ) {s s' : ℝ} (hs : s ∈ Icc (-u) t) (hs' : s' ∈ Icc (-u) t) : |s - s'| ≤ |q s 0 - q s' 0| / slowest α₁ β₁ v δ := by
  have h := never_slow (m := 0) sV (content_smooth contDiff_const) proper_smooth (rest_tame v0 low rate) few y rule hs hs'
  rw [slowest_is] at h
  rwa [le_div_iff₀ (slowest_pos few), mul_comm]

/-- **The mark zero is the size `a₀`.** A history that crosses the range and starts within `d` of the size `a₀` has this size at exactly one moment `s₀`, and `s₀` is at most `d / slowest` from zero. So if the clock shows the time since the start, it shows the time since space had the size `a₀`, up to this error. -/
theorem zero_mark {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (0 + 3 : ℕ) V) {H : W →L[ℂ] W} {α₁ β₁ t₀ v C₁ τ δ a₀ d : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α₁ β₁ → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α₁ β₁ → |Historywave.hill V q 0| ≤ C₁ * V q) (few : Real.exp (3 * (β₁ - α₁)) * δ < v)
    {q q' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {i j : ℕ} {Q₀ : ℝ → Fin (n + 1) → ℝ} (a : Across V H α₁ β₁ t₀ τ δ q q' z i j Q₀) (h₀ : a₀ ∈ Icc α₁ β₁) (near : |z.1 0 - a₀| ≤ d) :
    ∃ u t P₀, Crosses V (content fun _ => H) proper α₁ β₁ u t z Q₀ P₀ ∧ i * τ ≤ u ∧ j * τ ≤ t ∧ ∃ s₀ ∈ Icc (-u) t, Q₀ s₀ 0 = a₀ ∧ |s₀| ≤ d / slowest α₁ β₁ v δ ∧ ∀ s ∈ Icc (-u) t, (Q₀ s 0 = a₀ → s = s₀) ∧ |s - s₀| ≤ |Q₀ s 0 - a₀| / slowest α₁ β₁ v δ := by
  obtain ⟨rule, u, t, P₀, y, -, -, h₁, -, h₂, -⟩ := a
  obtain ⟨s₀, ⟨hs, e⟩, one⟩ := each_size (m := 0) sV (content_smooth contDiff_const) proper_smooth y h₀
  have i0 : (0 : ℝ) ∈ Icc (-u) t := ⟨by linarith [y.times.1], y.times.2⟩
  have far := fun s (h : s ∈ Icc (-u) t) => mark_size sV v0 low rate few y rule h hs
  refine ⟨u, t, P₀, y, h₁, h₂, s₀, hs, e, ?_, fun s h => ⟨fun e' => one s ⟨h, e'⟩, by rw [← e]; exact far s h⟩⟩
  have f := far 0 i0
  rw [zero_sub, abs_neg, e, y.start.1] at f
  exact f.trans (div_le_div_of_nonneg_right near (slowest_pos few).le)

#print axioms fast
#print axioms never_slow
#print axioms slowest_pos
#print axioms slowest_is
#print axioms mark_size
#print axioms zero_mark
end Zeromark
