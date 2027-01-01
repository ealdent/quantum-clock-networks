import OneTime
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- **An evaporating black hole is a clock.** What has come out of the hole is a reading: the number of quanta outside, or the energy outside, or the entropy that the hole has lost. The emission is random, so the reading scatters. This page makes a hand from the reading and shows how well it shows the time. Nothing is said about the law, about the inside of the hole or about its states. -/
namespace Emission
open scoped InnerProductSpace ComplexConjugate
open OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ν : Type*} [Fintype ν]

section reading

/-- A reading with finitely many outcomes. `P n v` is the part of the state `v` in which the outcome is `n`. Parts with different outcomes are at right angles, and the parts add up to the whole. -/
structure Reading (P : ν → V →L[ℂ] V) : Prop where
  apart : ∀ n m, n ≠ m → ∀ v w, ⟪P n v, P m w⟫_ℂ = 0
  whole : ∀ v, ∑ n, P n v = v

/-- The operator that has the value `f n` where the outcome is `n`. -/
noncomputable def hand (P : ν → V →L[ℂ] V) (f : ν → ℂ) : V →L[ℂ] V := ∑ n, f n • P n

variable {P : ν → V →L[ℂ] V}

theorem hand_apply (f : ν → ℂ) (v : V) : hand P f v = ∑ n, f n • P n v := by simp [hand]

variable (h : Reading P)
include h

/-- Reading twice gives the same outcome. -/
theorem Reading.again [DecidableEq ν] (n m : ν) (v : V) : P n (P m v) = if n = m then P m v else 0 := by
  have zero : ∀ n, n ≠ m → P n (P m v) = 0 := fun n hn => by
    have a : ⟪P n (P m v), P m v⟫_ℂ = 0 := h.apart n m hn _ _
    have b : ⟪P n (P m v), ∑ k, P k (P m v)⟫_ℂ = ⟪P n (P m v), P n (P m v)⟫_ℂ := by
      rw [inner_sum, Finset.sum_eq_single n (fun k _ hk => h.apart n k hk.symm _ _) (by simp)]
    rw [h.whole, a] at b
    exact inner_self_eq_zero.mp b.symm
  split_ifs with e
  · subst e
    have := h.whole (P n v)
    rwa [Finset.sum_eq_single n (fun k _ hk => zero k hk) (by simp)] at this
  · exact zero n e

theorem Reading.part (f : ν → ℂ) (n : ν) (v : V) : P n (hand P f v) = f n • P n v := by
  classical
  rw [hand_apply, map_sum, Finset.sum_eq_single n (fun k _ hk => by rw [map_smul, h.again, if_neg hk.symm, smul_zero]) (by simp), map_smul, h.again, if_pos rfl]

theorem Reading.inner (f g : ν → ℂ) (v w : V) : ⟪hand P f v, hand P g w⟫_ℂ = ∑ n, conj (f n) * g n * ⟪P n v, P n w⟫_ℂ := by
  rw [hand_apply, hand_apply, sum_inner]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_sum, Finset.sum_eq_single n (fun k _ hk => by rw [inner_smul_left, inner_smul_right, h.apart n k hk.symm, mul_zero, mul_zero]) (by simp), inner_smul_left, inner_smul_right, mul_assoc]

/-- The square of the length is the sum over the outcomes. -/
theorem Reading.square (f : ν → ℂ) (v : V) : ‖hand P f v‖ ^ 2 = ∑ n, ‖f n‖ ^ 2 * ‖P n v‖ ^ 2 := by
  have e := h.inner f f v v
  have s : ∀ x : V, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have c : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [s, c] at e
  exact_mod_cast e

theorem Reading.one (v : V) : hand P (fun _ => 1) v = v := by rw [hand_apply]; simp [h.whole]

/-- The weights of the outcomes add up to the square of the length. -/
theorem Reading.total (v : V) : ∑ n, ‖P n v‖ ^ 2 = ‖v‖ ^ 2 := by
  have := h.square (fun _ => 1) v
  rw [h.one] at this
  simp [this]

theorem Reading.sub (f : ν → ℂ) (z : ℂ) (v : V) : hand P f v - z • v = hand P (fun n => f n - z) v := by
  nth_rw 2 [← h.whole v]
  rw [hand_apply, hand_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [sub_smul]

/-- How far a hand is from pointing at `z`: the mean square over the outcomes. -/
theorem Reading.miss (f : ν → ℂ) (z : ℂ) (v : V) : ‖hand P f v - z • v‖ ^ 2 = ∑ n, ‖f n - z‖ ^ 2 * ‖P n v‖ ^ 2 := by rw [h.sub, h.square]

theorem Reading.small {f : ν → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) : ‖hand P f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h.square, ← h.total v]
  refine Finset.sum_le_sum fun n _ => ?_
  have : ‖f n‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hf n)
  nlinarith [sq_nonneg ‖P n v‖]

theorem Reading.full {f : ν → ℂ} (hf : ∀ n, ‖f n‖ = 1) (v : V) : ‖hand P f v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [h.square, ← h.total v]
  simp [hf]

/-- The opposite of a hand made from a reading. -/
theorem Reading.opposite [CompleteSpace V] (f : ν → ℂ) : adjoint (hand P f) = hand P (fun n => conj (f n)) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  have a := h.inner (fun n => conj (f n)) (fun _ => 1) v w
  have b := h.inner (fun _ => 1) f v w
  rw [h.one] at a b
  rw [a, b]
  simp

/-- A hand made from a reading can be exchanged with its opposite. So `κ = 0`. -/
theorem Reading.calm [CompleteSpace V] (f : ν → ℂ) (v : V) : ‖adjoint (hand P f) v‖ ^ 2 ≤ ‖hand P f v‖ ^ 2 + 0 * ‖v‖ ^ 2 := by
  rw [h.opposite, h.square, h.square, zero_mul, add_zero]
  simp

end reading

/-- Two directions differ by at most the angle between them. -/
theorem turn_near (a b : ℝ) : ‖turn a - turn b‖ ^ 2 ≤ (a - b) ^ 2 := by
  have e : ‖turn a - turn b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
    rw [turn, turn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b
  rw [e]
  linarith [Real.one_sub_sq_div_two_le_cos (x := a - b)]

/-- Two angles of a dial are at least as far apart as this. -/
theorem chord {a b : ℝ} (h : |a - b| ≤ 1 / 2) : 4 * |a - b| ≤ ‖turn (2 * Real.pi * a) - turn (2 * Real.pi * b)‖ := by
  have e : ‖turn (2 * Real.pi * a) - turn (2 * Real.pi * b)‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * (a - b)) := by
    rw [mul_sub (2 * Real.pi), Real.cos_sub, turn, turn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * a) + Real.sin_sq_add_cos_sq (2 * Real.pi * b)
  have pi0 := Real.pi_pos
  have c := Real.cos_le_one_sub_mul_cos_sq (x := 2 * Real.pi * (a - b)) (by rw [abs_mul, abs_of_pos (by positivity)]; nlinarith)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [e, mul_pow, sq_abs]
  have : 2 / Real.pi ^ 2 * (2 * Real.pi * (a - b)) ^ 2 = 8 * (a - b) ^ 2 := by field_simp; ring
  linarith

section time
variable {T r v ω : ℝ} {m : ℝ → ℝ}

/-- The time that is read off from the outcome `x`, if `m t` is what is expected at the time `t`: the last time in the stretch at which no more than `x` is expected. -/
noncomputable def read (m : ℝ → ℝ) (T x : ℝ) : ℝ := sSup ({t | (0 ≤ t ∧ t < T) ∧ m t ≤ x} ∪ {0})

theorem read_bdd (hT : 0 < T) (x : ℝ) : BddAbove ({t | (0 ≤ t ∧ t < T) ∧ m t ≤ x} ∪ {0}) :=
  ⟨T, fun t ht => by rcases ht with ht | rfl; exacts [ht.1.2.le, hT.le]⟩

theorem read_mem (hT : 0 < T) (x : ℝ) : 0 ≤ read m T x ∧ read m T x ≤ T :=
  ⟨le_csSup (read_bdd hT x) (Or.inr rfl), csSup_le ⟨0, Or.inr rfl⟩ fun t ht => by rcases ht with ht | rfl; exacts [ht.1.2.le, hT.le]⟩

/-- A larger outcome is not read as an earlier time. -/
theorem read_mono (hT : 0 < T) {x y : ℝ} (h : x ≤ y) : read m T x ≤ read m T y :=
  csSup_le_csSup (read_bdd hT y) ⟨0, Or.inr rfl⟩ fun t ht => by rcases ht with ht | rfl; exacts [Or.inl ⟨ht.1, ht.2.trans h⟩, Or.inr rfl]

/-- **The error of the time that is read off.** Let what is expected grow at least at the rate `r`. It may grow unevenly, and it may jump. If the outcome differs from what is expected at the time `t`, then the time that is read off differs from `t` by at most this difference divided by `r`. -/
theorem read_near (hr : 0 < r) (grows : ∀ s t, 0 ≤ s → s ≤ t → t < T → r * (t - s) ≤ m t - m s) (x : ℝ) {t : ℝ} (h0 : 0 ≤ t) (hT : t < T) : |read m T x - t| ≤ |x - m t| / r := by
  have p : 0 < T := h0.trans_lt hT
  rcases le_total (m t) x with h | h
  · have a : t ≤ read m T x := le_csSup (read_bdd p x) (Or.inl ⟨⟨h0, hT⟩, h⟩)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), sub_le_iff_le_add]
    refine csSup_le ⟨0, Or.inr rfl⟩ fun u hu => ?_
    rcases hu with hu | rfl
    · rcases le_total u t with q | q
      · have : 0 ≤ (x - m t) / r := div_nonneg (by linarith) hr.le
        linarith
      · have := grows t u h0 q hu.1.2
        rw [← sub_le_iff_le_add, le_div_iff₀ hr]
        linarith [hu.2]
    · have : 0 ≤ (x - m t) / r := div_nonneg (by linarith) hr.le
      linarith
  · have a : read m T x ≤ t := by
      refine csSup_le ⟨0, Or.inr rfl⟩ fun u hu => ?_
      rcases hu with hu | rfl
      · by_contra q
        push_neg at q
        have := grows t u h0 q.le hu.1.2
        nlinarith [hu.2, mul_pos hr (sub_pos.mpr q)]
      · exact h0
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), neg_sub, neg_sub]
    have y : 0 ≤ (m t - x) / r := div_nonneg (by linarith) hr.le
    rcases le_total (t - (m t - x) / r) 0 with q | q
    · linarith [(read_mem (m := m) p x).1]
    · have := grows _ t q (by linarith) hT
      rw [sub_sub_cancel, mul_div_cancel₀ _ hr.ne'] at this
      have : t - (m t - x) / r ≤ read m T x := le_csSup (read_bdd p x) (Or.inl ⟨⟨q, by linarith⟩, by linarith⟩)
      linarith

/-- The hand made from a reading. The outcome `n` has the value `x n`, for instance the number of quanta outside. The hand points at the angle of the time that is read off. -/
noncomputable def dial (P : ν → V →L[ℂ] V) (x : ν → ℝ) (m : ℝ → ℝ) (T ω : ℝ) : V →L[ℂ] V := hand P fun n => turn (ω * read m T (x n))

/-- **What is asked of the emission.** `Φ` is the state of the hole, its radiation and everything else. It never changes. At each outside time `t` from `0` to `T` there is a reading `P t` of what is outside the hole. It has the outcomes `n` with the values `x n`. At the time `t` the value `m t` is expected.

* `grows`: what is expected grows at least at the rate `r`.
* `scatter`: at each time, the mean square difference between the outcome and what is expected is at most `v`.

Nothing is said about a law, about the inside of the hole, about its states, or about whether the evaporation can be undone. The state of hole and radiation together may be pure, and there is no second side. -/
structure Steady (P : ℝ → ν → V →L[ℂ] V) (x : ν → ℝ) (Φ : V) (T : ℝ) (m : ℝ → ℝ) (r v : ℝ) : Prop where
  one : ‖Φ‖ = 1
  reads : ∀ t, 0 ≤ t → t < T → Reading (P t)
  rate : 0 < r
  grows : ∀ s t, 0 ≤ s → s ≤ t → t < T → r * (t - s) ≤ m t - m s
  scatter : ∀ t, 0 ≤ t → t < T → ∑ n, (x n - m t) ^ 2 * ‖P t n Φ‖ ^ 2 ≤ v

variable {P : ℝ → ν → V →L[ℂ] V} {x : ν → ℝ} {Φ : V}

/-- **The hand made from the emission shows the time.** At each outside time `t` of the stretch, the hand points at the angle `ω t` up to `|ω| √v / r`. The square of this is the mean square error. -/
theorem Steady.shows (h : Steady P x Φ T m r v) (ω : ℝ) {t : ℝ} (h0 : 0 ≤ t) (hT : t < T) : ‖dial (P t) x m T ω Φ - turn (ω * t) • Φ‖ ≤ |ω| * √v / r := by
  have hr := h.rate
  have s := h.scatter t h0 hT
  have v0 : 0 ≤ v := le_trans (Finset.sum_nonneg fun n _ => by positivity) s
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dial, (h.reads t h0 hT).miss, div_pow, mul_pow, sq_abs, Real.sq_sqrt v0]
  calc _ ≤ ∑ n, ω ^ 2 / r ^ 2 * ((x n - m t) ^ 2 * ‖P t n Φ‖ ^ 2) := Finset.sum_le_sum fun n _ => by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ((turn_near _ _).trans ?_) (sq_nonneg _)
        have a := read_near hr h.grows (x n) h0 hT
        have b : (read m T (x n) - t) ^ 2 ≤ (x n - m t) ^ 2 / r ^ 2 := by
          rw [← div_pow, ← sq_abs, ← sq_abs ((x n - m t) / r), abs_div, abs_of_pos hr]
          gcongr
        calc (ω * read m T (x n) - ω * t) ^ 2 = ω ^ 2 * (read m T (x n) - t) ^ 2 := by ring
          _ ≤ ω ^ 2 * ((x n - m t) ^ 2 / r ^ 2) := by gcongr
          _ = _ := by ring
    _ = ω ^ 2 / r ^ 2 * ∑ n, (x n - m t) ^ 2 * ‖P t n Φ‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ω ^ 2 / r ^ 2 * v := by gcongr
    _ = _ := by ring

theorem Steady.dial_small (h : Steady P x Φ T m r v) (ω t : ℝ) (h0 : 0 ≤ t) (hT : t < T) : ‖dial (P t) x m T ω‖ ≤ 1 := (h.reads t h0 hT).small fun _ => (turn_norm _).le

end time

section law
variable {P : ν → V →L[ℂ] V}

/-- If there is a law `U` that takes the state `Φ` to the state `U t Φ`, then the reading `P` at the time `t`, seen from the state `Φ`, is `P` moved back by `U t`. -/
noncomputable def back (U : ℝ → V ≃ₗᵢ[ℂ] V) (P : ν → V →L[ℂ] V) (t : ℝ) (n : ν) : V →L[ℂ] V := ((U t).symm.toContinuousLinearEquiv : V →L[ℂ] V) ∘L P n ∘L ((U t).toContinuousLinearEquiv : V →L[ℂ] V)

omit [Fintype ν] in
theorem back_apply (U : ℝ → V ≃ₗᵢ[ℂ] V) (t : ℝ) (n : ν) (v : V) : back U P t n v = (U t).symm (P n (U t v)) := rfl

theorem Reading.back (h : Reading P) (U : ℝ → V ≃ₗᵢ[ℂ] V) (t : ℝ) : Reading (back U P t) where
  apart n k hnk v w := by rw [back_apply, back_apply, LinearIsometryEquiv.inner_map_map, h.apart n k hnk]
  whole v := by simp only [back_apply, ← map_sum, h.whole, LinearIsometryEquiv.symm_apply_apply]

/-- **The same with a law.** Then the weights are those of the outcomes in the state `U t Φ`. -/
theorem lawful {x : ν → ℝ} {U : ℝ → V ≃ₗᵢ[ℂ] V} {Φ : V} {T r v : ℝ} {m : ℝ → ℝ} (one : ‖Φ‖ = 1) (reads : Reading P) (rate : 0 < r) (grows : ∀ s t, 0 ≤ s → s ≤ t → t < T → r * (t - s) ≤ m t - m s) (scatter : ∀ t, 0 ≤ t → t < T → ∑ n, (x n - m t) ^ 2 * ‖P n (U t Φ)‖ ^ 2 ≤ v) : Steady (Emission.back U P) x Φ T m r v where
  one := one
  reads t _ _ := reads.back U t
  rate := rate
  grows := grows
  scatter t t0 tT := by simpa only [back_apply, LinearIsometryEquiv.norm_map] using scatter t t0 tT

end law

#print axioms hand_apply
#print axioms Reading.again
#print axioms Reading.part
#print axioms Reading.inner
#print axioms Reading.square
#print axioms Reading.one
#print axioms Reading.total
#print axioms Reading.sub
#print axioms Reading.miss
#print axioms Reading.small
#print axioms Reading.full
#print axioms Reading.opposite
#print axioms Reading.calm
#print axioms turn_near
#print axioms chord
#print axioms read_bdd
#print axioms read_mem
#print axioms read_mono
#print axioms read_near
#print axioms Steady.shows
#print axioms Steady.dial_small
#print axioms back_apply
#print axioms Reading.back
#print axioms lawful
end Emission
