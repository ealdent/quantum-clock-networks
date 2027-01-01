import ProfilesReadings
import Awhile

/-!
# Calibration from conditional distributions

For the flat profile the Kolmogorov distance between distributions of
the second reading is the distance between first readings capped at one.
Local distances recover the scale of the whole positive half-line.
-/

noncomputable section
namespace RelativeProfiles
open Set

/-- Largest absolute difference of two threshold probabilities.
    The functions being compared are cumulative distributions. -/
def gap (F G : ℝ → ℝ) : ℝ := sSup (range fun c => |F c - G c|)
def law (t : ℝ) := fun c => probability t c flat

private theorem threshold_bound (s t c : ℝ) :
    |law s c - law t c| ≤ min |s - t| 1 := by
  apply le_min
  · rw [law, law, flat_cdf, flat_cdf, clip, clip]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [show c - s - (c - t) = t - s by ring, abs_sub_comm t s, sub_self, abs_zero]
    exact max_le (le_refl _) (abs_nonneg _)
  · have a := bounds s c flat
    have b := bounds t c flat
    unfold law
    rw [abs_le]
    constructor <;> linarith

private theorem witness {s t : ℝ} (h : s ≤ t) :
    |law s (s + 1) - law t (s + 1)| = min |s - t| 1 := by
  rw [law, law, flat_cdf, flat_cdf, clip, clip, add_sub_cancel_left,
    min_self, max_eq_left zero_le_one, min_eq_left (by linarith : s + 1 - t ≤ 1),
    abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (by
      have a : max (s + 1 - t) 0 ≤ 1 := max_le (by linarith) zero_le_one
      exact sub_nonneg.mpr a)]
  rcases le_total (t - s) 1 with p | p
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- Exact distance, measured using ordinary probabilities in one state. -/
theorem distance (s t : ℝ) : gap (law s) (law t) = min |s - t| 1 := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total s t with h | h
    · exact ⟨s + 1, witness h⟩
    · exact ⟨t + 1, by beta_reduce; rw [abs_sub_comm, witness h, abs_sub_comm]⟩
  · rintro _ ⟨c, rfl⟩
    exact threshold_bound _ _ _

variable {R : Type*} {τ : R → ℝ} {F : R → ℝ → ℝ}

theorem calibration (inj : Function.Injective τ) (obs : ∀ r, F r = law (τ r)) :
    Pace.Part (fun r q => gap (F r) (F q)) 1 τ where
  inj := inj
  pos := zero_lt_one
  first ε e := ⟨1, zero_lt_one, fun r q h => by
    rw [obs, obs, distance, min_eq_left h.le, one_mul, sub_self, abs_zero]
    exact mul_nonneg e.le (abs_nonneg _)⟩
  small ε e := ⟨min ε 1, lt_min e zero_lt_one, fun r q h => by
    rw [obs, obs, distance] at h
    rcases min_lt_iff.mp h with p | p
    · exact p.trans_le (min_le_left _ _)
    · exact False.elim (not_lt_of_ge (min_le_right _ _) p)⟩

/-- Affine uniqueness on the positive half-line. Restrict to intervals
    containing two fixed readings, then use them to identify both affine
    coefficients across all the intervals. -/
theorem one_time (inj : Function.Injective τ) (fill : range τ = Ioi 0)
    (obs : ∀ r, F r = law (τ r)) {k : ℝ} {σ : R → ℝ}
    (fit : Pace.Part (fun r q => gap (F r) (F q)) k σ) :
    ∃ c d : ℝ, d ≠ 0 ∧ ∀ r, σ r = c + d * τ r := by
  obtain ⟨p, hp⟩ : ∃ p, τ p = 1 := by
    change (1 : ℝ) ∈ range τ
    rw [fill, mem_Ioi]
    exact zero_lt_one
  obtain ⟨q, hq⟩ : ∃ q, τ q = 2 := by
    change (2 : ℝ) ∈ range τ
    rw [fill, mem_Ioi]
    norm_num
  haveI : Nonempty R := ⟨p⟩
  let g := Function.invFun τ
  have left : ∀ r, g (τ r) = r := Function.leftInverse_invFun inj
  have right : ∀ x, 0 < x → τ (g x) = x := fun x hx =>
    Function.invFun_eq (by change x ∈ range τ; rw [fill]; exact hx)
  refine ⟨2 * σ p - σ q, σ q - σ p, sub_ne_zero.mpr (fun e => ?_), fun r => ?_⟩
  · have a := congrArg τ (fit.inj e)
    linarith
  have tr : 0 < τ r := show τ r ∈ Ioi 0 by rw [← fill]; exact ⟨r, rfl⟩
  let a := min 1 (τ r)
  let b := max 2 (τ r)
  have low : 0 < a := lt_min zero_lt_one tr
  have a1 : a ≤ 1 := min_le_left _ _
  have b2 : 2 ≤ b := le_max_left _ _
  have ab : a ≤ b := by linarith
  have pos : ∀ x ∈ Icc a b, 0 < x := fun _ h => low.trans_le h.1
  have i : InjOn (fun x => σ (g x)) (Icc a b) := fun x hx y hy e => by
    rw [← right x (pos _ hx), ← right y (pos _ hy), fit.inj e]
  have part := calibration inj obs
  obtain ⟨m, _, line⟩ := Awhile.straight ab i part.pos fit.pos (by
    intro ε h
    obtain ⟨δ, d, st⟩ := Pace.steps part fit h
    refine ⟨δ, d, fun x hx y hy l => ?_⟩
    have e := st (g x) (g y) (by rwa [right x (pos _ hx), right y (pos _ hy)])
    rwa [right x (pos _ hx), right y (pos _ hy)] at e)
  have ep := line (τ p) (by rw [hp]; exact ⟨a1, by linarith⟩)
  have eq := line (τ q) (by rw [hq]; exact ⟨by linarith, b2⟩)
  have er := line (τ r) ⟨min_le_right _ _, le_max_right _ _⟩
  rw [left, hp] at ep
  rw [left, hq] at eq
  rw [left] at er
  rw [er, ep, eq]
  ring

#print axioms distance
#print axioms calibration
#print axioms one_time
end RelativeProfiles
