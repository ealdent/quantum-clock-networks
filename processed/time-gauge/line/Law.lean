import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Emerge
import Line

/- The readings of a dial are in a line, and a reading halfway between two
   others is reached from the first by the same change that leads on to the
   second. This file shows that the readings then follow one law of change
   exp(t A), with a number t for each reading. Nothing is assumed about
   numbers, durations or a law. -/
namespace Law
open NormedSpace Set Topology Filter Metric

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Sizes below which a change has one small logarithm. -/
structure Small (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (r δ : ℝ) : Prop where
  rpos : 0 < r
  dpos : 0 < δ
  one : ∀ a b : A, ‖a‖ < 2 * r → ‖b‖ < 2 * r → exp ℝ a = exp ℝ b → a = b
  near : ∀ a : A, ‖a‖ < r → ‖exp ℝ a - 1‖ < 1
  onto : ∀ u : A, ‖u - 1‖ < δ → ∃ a : A, ‖a‖ < r ∧ exp ℝ a = u
  fine : ∀ ε > 0, ∃ η > 0, ∀ u : A, ‖u - 1‖ < η → ∃ a : A, ‖a‖ < ε ∧ exp ℝ a = u

theorem exp_near : ∀ ε > 0, ∃ η > 0, ∀ a : A, ‖a‖ < η → ‖exp ℝ a - 1‖ < ε := by
  intro ε he
  have c : ContinuousAt (exp ℝ : A → A) 0 := (exp_continuous (𝕂 := ℝ) (𝔸 := A)).continuousAt
  obtain ⟨η, h, b⟩ := Metric.continuousAt_iff.mp c ε he
  refine ⟨η, h, fun a ha => ?_⟩
  have := b (by rwa [dist_zero_right])
  rwa [exp_zero, dist_eq_norm] at this

/-- Such sizes exist, as small as wanted. -/
theorem small (bound : ℝ) (hb : 0 < bound) : ∃ r δ, r < bound ∧ Small A r δ := by
  have d : HasStrictFDerivAt (exp ℝ : A → A) ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  have left := d.eventually_left_inverse
  have right := d.eventually_right_inverse
  have tend := d.localInverse_tendsto
  rw [exp_zero] at right tend
  obtain ⟨r1, h1, b1⟩ := Metric.eventually_nhds_iff.mp left
  obtain ⟨r2, h2, b2⟩ := exp_near (A := A) 1 one_pos
  have fine : ∀ ε > 0, ∃ η > 0, ∀ u : A, ‖u - 1‖ < η → ∃ a : A, ‖a‖ < ε ∧ exp ℝ a = u := by
    intro ε he
    obtain ⟨η, h, b⟩ := Metric.eventually_nhds_iff.mp
      (right.and (tend.eventually (Metric.ball_mem_nhds (0 : A) he)))
    refine ⟨η, h, fun u hu => ?_⟩
    have := b (by rwa [dist_eq_norm] : dist u 1 < η)
    exact ⟨_, by simpa using this.2, this.1⟩
  have rp : 0 < min (min (r1/2) r2) (bound/2) := by positivity
  obtain ⟨δ, dp, on⟩ := fine _ rp
  refine ⟨_, δ, lt_of_le_of_lt (min_le_right _ _) (by linarith), rp, dp, ?_, ?_, on, fine⟩
  · intro a b ha hb e
    have le : 2 * min (min (r1/2) r2) (bound/2) ≤ r1 := by
      have := (min_le_left (min (r1/2) r2) (bound/2)).trans (min_le_left _ _)
      linarith
    have la := b1 (by rw [dist_zero_right]; exact ha.trans_le le : dist a 0 < r1)
    have lb := b1 (by rw [dist_zero_right]; exact hb.trans_le le : dist b 0 < r1)
    rw [← la, ← lb, e]
  · exact fun a ha => b2 a (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _)))

omit [CompleteSpace A] in
/-- Two small changes with the same square are the same. -/
theorem root {x y : A} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) (e : x * x = y * y) : x = y := by
  have key : (x - y) + (x - y) = -((x - 1) * (x - y) + (x - y) * (y - 1)) := by
    have : (x - 1) * (x - y) + (x - y) * (y - 1) = x * x - y * y - ((x - y) + (x - y)) := by noncomm_ring
    rw [this, e]; abel
  by_contra ne
  have pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have twice : ‖(x - y) + (x - y)‖ = 2 * ‖x - y‖ := by
    rw [← two_smul ℝ (x - y), norm_smul]; norm_num
  have : 2 * ‖x - y‖ ≤ ‖x - 1‖ * ‖x - y‖ + ‖x - y‖ * ‖y - 1‖ := by
    rw [← twice, key, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  nlinarith

theorem exp_add_smul (a : A) (s t : ℝ) : exp ℝ ((s + t) • a) = exp ℝ (s • a) * exp ℝ (t • a) := by
  rw [add_smul]
  exact exp_add_of_commute ((Commute.refl a).smul_left s |>.smul_right t)
end Algebra

/-! ## A dial whose readings are in a line -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {K : Type*} [LinearOrder K] [TopologicalSpace K]

/-- The change from x to y. -/
def change (V : K → Aˣ) (x y : K) : A := ((V y * (V x)⁻¹ : Aˣ) : A)

/-- What is assumed. `f x y` measures how different two readings are. The
    readings are in a line (`wide`). A reading as different from one as
    from the other is reached and left by the same change (`halves`). Small
    differences are small changes, and the other way round. -/
structure Even (f : K → K → ℝ) (V : K → Aˣ) (δ : ℝ) : Prop where
  cont : Continuous fun p : K × K => f p.1 p.2
  symm : ∀ x y, f x y = f y x
  zero : ∀ x, f x x = 0
  pos : ∀ {x y}, x ≠ y → 0 < f x y
  wide : ∀ {x y z}, x < y → y < z → f x y < f x z ∧ f y z < f x z
  halves : ∀ {x y z}, x < y → y < z → f x y = f y z → change V x y = change V y z
  frames : ∀ ε > 0, ∃ η > 0, ∀ x y, f x y < η → ‖change V x y - 1‖ < ε
  seen : ∀ ε > 0, ∃ η > 0, ∀ x y, ‖change V x y - 1‖ < η → f x y < ε
  short : ∀ x y, ‖change V x y - 1‖ < δ ∧ ‖change V x y - 1‖ < 1

section Change
omit [NormedAlgebra ℝ A] [CompleteSpace A] [LinearOrder K] [TopologicalSpace K]
theorem change_self (V : K → Aˣ) (x : K) : change V x x = 1 := by simp [change]
theorem change_mul (V : K → Aˣ) (x y z : K) : change V y z * change V x y = change V x z := by
  simp [change, ← Units.val_mul, mul_assoc]
end Change

namespace Even
variable {f : K → K → ℝ} {V : K → Aˣ} {r δ : ℝ} (e : Even f V δ)
include e

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem apart {x y : K} (h : x ≠ y) : change V x y ≠ 1 := by
  intro c
  obtain ⟨η, hη, b⟩ := e.seen _ (e.pos h)
  exact lt_irrefl _ (b x y (by rwa [c, sub_self, norm_zero]))

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- There is a reading halfway between any two. -/
theorem middle [PreconnectedSpace K] {x z : K} (h : x < z) : ∃ y, x < y ∧ y < z ∧ f x y = f y z := by
  have c : Continuous fun y => f x y - f y z :=
    (e.cont.comp (by fun_prop : Continuous fun y : K => (x, y))).sub
      (e.cont.comp (by fun_prop : Continuous fun y : K => (y, z)))
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge c
    (⟨x, by rw [e.zero]; linarith [e.pos h.ne]⟩ : ∃ y, f x y - f y z ≤ 0)
    (⟨z, by rw [e.zero]; linarith [e.pos h.ne]⟩ : ∃ y, 0 ≤ f x y - f y z)
  have hy : f x y = f y z := sub_eq_zero.mp hy
  have pos := e.pos h.ne
  refine ⟨y, ?_, ?_, hy⟩
  · by_contra no
    rcases (not_lt.mp no).eq_or_lt with rfl | lt
    · rw [e.zero] at hy; linarith
    · have := (e.wide lt h).1
      rw [e.symm y x] at this; linarith
  · by_contra no
    rcases (not_lt.mp no).eq_or_lt with rfl | lt
    · rw [e.zero] at hy; linarith
    · have := (e.wide h lt).2
      rw [e.symm z y] at this; linarith

/-- Halving again and again closes in on every reading. -/
theorem cell [PreconnectedSpace K] {a b : K} (ab : a < b) (S : A) (hS : exp ℝ S = change V a b)
    (near : ∀ t ∈ Icc (0:ℝ) 1, ‖exp ℝ (t • S) - 1‖ < 1) (n : ℕ) (x : K) (hx : x ∈ Icc a b) :
    ∃ p q t, p ≤ x ∧ x ≤ q ∧ p < q ∧ 0 ≤ t ∧ t + (1/2)^n ≤ (1:ℝ) ∧
      change V a p = exp ℝ (t • S) ∧ change V p q = exp ℝ (((1/2:ℝ)^n) • S) := by
  induction n with
  | zero => exact ⟨a, b, 0, hx.1, hx.2, ab, le_refl _, by simp, by simp [change_self], by simp [hS]⟩
  | succ n ih =>
    obtain ⟨p, q, t, px, xq, pq, t0, t1, hp, hq⟩ := ih
    obtain ⟨c, pc, cq, hc⟩ := e.middle pq
    have half := e.halves pc cq hc
    have w : ((1/2:ℝ)^n) = (1/2)^(n+1) + (1/2)^(n+1) := by ring
    have w0 : (0:ℝ) < (1/2)^(n+1) := by positivity
    have same : change V p c = exp ℝ (((1/2:ℝ)^(n+1)) • S) := by
      refine root (e.short _ _).2 (near _ ⟨w0.le, by linarith⟩) ?_
      rw [← exp_add_smul, ← w, ← hq, ← change_mul V p c q, ← half]
    rcases le_total x c with h | h
    · exact ⟨p, c, t, px, h, pc, t0, by linarith, hp, same⟩
    · refine ⟨c, q, (1/2)^(n+1) + t, h, xq, cq, by linarith, by linarith, ?_, half ▸ same⟩
      rw [← change_mul V a p c, hp, same, exp_add_smul]

/-- Every reading between a and b is reached by part of the change from a to b. -/
theorem reach [PreconnectedSpace K] {a b : K} (ab : a < b) (S : A) (hS : exp ℝ S = change V a b)
    (near : ∀ t ∈ Icc (0:ℝ) 1, ‖exp ℝ (t • S) - 1‖ < 1) {x : K} (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, change V a x = exp ℝ (t • S) := by
  have compact : IsCompact ((fun t : ℝ => exp ℝ (t • S)) '' Icc 0 1) :=
    isCompact_Icc.image ((exp_continuous (𝕂 := ℝ) (𝔸 := A)).comp (continuous_id.smul continuous_const))
  suffices h : change V a x ∈ closure ((fun t : ℝ => exp ℝ (t • S)) '' Icc 0 1) by
    rw [compact.isClosed.closure_eq] at h
    obtain ⟨t, ht, h⟩ := h
    exact ⟨t, ht, h.symm⟩
  rw [Metric.mem_closure_iff]
  intro ε he
  have big : 0 < ‖(1:A)‖ + 1 := by positivity
  obtain ⟨η, hη, small⟩ := e.frames (ε / (‖(1:A)‖ + 1)) (by positivity)
  obtain ⟨θ, hθ, small'⟩ := e.seen η hη
  obtain ⟨ζ, hζ, small''⟩ := exp_near (A := A) θ hθ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖((1/2:ℝ)^n) • S‖ < ζ := by
    have : Tendsto (fun n : ℕ => ((1/2:ℝ)^n) • S) atTop (𝓝 ((0:ℝ) • S)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).smul_const S
    rw [zero_smul] at this
    obtain ⟨n, hn⟩ := (this.eventually (Metric.ball_mem_nhds (0:A) hζ)).exists
    exact ⟨n, by simpa using hn⟩
  obtain ⟨p, q, t, px, xq, pq, t0, t1, hp, hq⟩ := e.cell ab S hS near n x hx
  have w0 : (0:ℝ) < (1/2)^n := by positivity
  have mem : t ∈ Icc (0:ℝ) 1 := ⟨t0, by linarith⟩
  refine ⟨_, ⟨t, mem, rfl⟩, ?_⟩
  have fpq : f p q < η := small' p q (by rw [hq]; exact small'' _ hn)
  have fpx : f p x < η := by
    rcases px.eq_or_lt with rfl | h
    · rw [e.zero]; exact hη
    rcases xq.eq_or_lt with rfl | h'
    · exact fpq
    · exact (e.wide h h').1.trans fpq
  have c := small p x fpx
  have bound : ‖exp ℝ (t • S)‖ ≤ ‖(1:A)‖ + 1 := by
    calc ‖exp ℝ (t • S)‖ = ‖1 + (exp ℝ (t • S) - 1)‖ := by congr 1; abel
      _ ≤ ‖(1:A)‖ + ‖exp ℝ (t • S) - 1‖ := norm_add_le _ _
      _ ≤ _ := by linarith [near t mem]
  rw [dist_eq_norm, ← change_mul V a p x, hp]
  calc ‖change V p x * exp ℝ (t • S) - exp ℝ (t • S)‖ = ‖(change V p x - 1) * exp ℝ (t • S)‖ := by
        rw [sub_mul, one_mul]
    _ ≤ ‖change V p x - 1‖ * ‖exp ℝ (t • S)‖ := norm_mul_le _ _
    _ ≤ ‖change V p x - 1‖ * (‖(1:A)‖ + 1) := by gcongr
    _ < ε / (‖(1:A)‖ + 1) * (‖(1:A)‖ + 1) := by gcongr
    _ = ε := by field_simp

omit e [CompleteSpace A] [LinearOrder K] [TopologicalSpace K] in
theorem smul_norm (S : A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖t • S‖ ≤ ‖S‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

omit e [CompleteSpace A] [LinearOrder K] [TopologicalSpace K] in
theorem cancel (sm : Small A r δ) {S : A} (S0 : S ≠ 0) {s t : ℝ} (hs : ‖s • S‖ < r) (ht : ‖t • S‖ < r)
    (h : exp ℝ (s • S) = exp ℝ (t • S)) : s = t := by
  have rp := sm.rpos
  have := sm.one _ _ (by linarith) (by linarith) h
  exact smul_left_injective ℝ S0 this

/-- Numbers for the readings between a and b. -/
theorem segment [PreconnectedSpace K] (sm : Small A r δ) {a b : K} (ab : a < b) (S : A) (hr : ‖S‖ < r)
    (hS : exp ℝ S = change V a b) : ∃ τ : K → ℝ, StrictMonoOn τ (Icc a b) ∧
      ∀ x ∈ Icc a b, τ x ∈ Icc (0:ℝ) 1 ∧ change V a x = exp ℝ (τ x • S) := by
  have near : ∀ {S : A}, ‖S‖ < r → ∀ t ∈ Icc (0:ℝ) 1, ‖exp ℝ (t • S) - 1‖ < 1 := fun h t ht =>
    sm.near _ ((smul_norm _ ht).trans_lt h)
  have S0 : S ≠ 0 := by
    rintro rfl
    exact e.apart ab.ne (by rw [← hS, exp_zero])
  have all : ∀ x, ∃ t : ℝ, x ∈ Icc a b → t ∈ Icc (0:ℝ) 1 ∧ change V a x = exp ℝ (t • S) := by
    intro x
    by_cases hx : x ∈ Icc a b
    · obtain ⟨t, h⟩ := e.reach ab S hS (near hr) hx
      exact ⟨t, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose τ hτ using all
  refine ⟨τ, fun x hx y hy xy => ?_, hτ⟩
  obtain ⟨sx, cx⟩ := hτ x hx
  obtain ⟨sy, cy⟩ := hτ y hy
  have ne : τ x ≠ τ y := by
    intro h
    apply e.apart xy.ne
    have : change V x y * change V a x = change V a x := by rw [change_mul, cy, cx, h]
    calc change V x y = change V x y * (change V a x * change V x a) := by
          rw [change_mul, change_self, mul_one]
      _ = 1 := by rw [← mul_assoc, this, change_mul, change_self]
  refine lt_of_le_of_ne ?_ ne
  have ay := hx.1.trans_lt xy
  have hr' : ‖τ y • S‖ < r := (smul_norm S sy).trans_lt hr
  obtain ⟨t, ht, ct⟩ := e.reach ay (τ y • S) cy.symm (near hr') (x := x) ⟨hx.1, xy.le⟩
  rw [smul_smul] at ct
  have := cancel sm S0 ((smul_norm S sx).trans_lt hr)
    (by rw [← smul_smul]; exact (smul_norm _ ht).trans_lt hr') (cx.symm.trans ct)
  rw [this]
  exact mul_le_of_le_one_left sy.1 ht.2

/-- **One law and a number for each reading.** -/
theorem law [PreconnectedSpace K] (sm : Small A r δ) {a b : K} (ab : a < b) :
    ∃ (S : A) (τ : K → ℝ), ‖S‖ < r ∧ S ≠ 0 ∧ StrictMono τ ∧ (∀ x, ‖τ x • S‖ < r) ∧
      ∀ x y, change V x y = exp ℝ ((τ y - τ x) • S) := by
  obtain ⟨S, hr, hS⟩ := sm.onto _ (e.short a b).1
  have S0 : S ≠ 0 := by
    rintro rfl
    exact e.apart ab.ne (by rw [← hS, exp_zero])
  -- a longer stretch has the same law in another unit
  have wider : ∀ lo hi, lo ≤ a → b ≤ hi → ∃ s : K → ℝ, StrictMonoOn s (Icc lo hi) ∧
      ∀ x ∈ Icc lo hi, ‖s x • S‖ < r ∧ change V a x = exp ℝ (s x • S) := by
    intro lo hi hlo hhi
    have lh : lo < hi := hlo.trans_lt (ab.trans_le hhi)
    obtain ⟨T, hrT, hT⟩ := sm.onto _ (e.short lo hi).1
    obtain ⟨τ, mono, hτ⟩ := e.segment sm lh T hrT hT
    have ma : a ∈ Icc lo hi := ⟨hlo, ab.le.trans hhi⟩
    have mb : b ∈ Icc lo hi := ⟨hlo.trans ab.le, hhi⟩
    have from_a : ∀ x ∈ Icc lo hi, change V a x = exp ℝ ((τ x - τ a) • T) := by
      intro x hx
      have h1 : exp ℝ ((τ x - τ a) • T) * change V lo a = change V lo x := by
        rw [(hτ a ma).2, (hτ x hx).2, ← exp_add_smul, sub_add_cancel]
      calc change V a x = change V a x * (change V lo a * change V a lo) := by
            rw [change_mul, change_self, mul_one]
        _ = change V lo x * change V a lo := by rw [← mul_assoc, change_mul]
        _ = _ := by rw [← h1, mul_assoc, change_mul, change_self, mul_one]
    have size : ∀ x ∈ Icc lo hi, ‖(τ x - τ a) • T‖ < r := by
      intro x hx
      refine lt_of_le_of_lt ?_ hrT
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [(hτ x hx).1.1, (hτ a ma).1.2]
      · linarith [(hτ x hx).1.2, (hτ a ma).1.1]
    have c0 : 0 < τ b - τ a := sub_pos.mpr (mono ma mb ab)
    have rp := sm.rpos
    have ST : S = (τ b - τ a) • T :=
      sm.one _ _ (by linarith) (by linarith [size b mb]) (by rw [hS, from_a b mb])
    have back : ∀ x, ((τ x - τ a) / (τ b - τ a)) • S = (τ x - τ a) • T := by
      intro x
      rw [ST, smul_smul, div_mul_cancel₀ _ c0.ne']
    refine ⟨fun x => (τ x - τ a) / (τ b - τ a), fun x hx y hy xy => ?_, fun x hx => ?_⟩
    · exact div_lt_div_of_pos_right (by linarith [mono hx hy xy]) c0
    · simp only [back]
      exact ⟨size x hx, from_a x hx⟩
  have all : ∀ x, ∃ s : ℝ, ‖s • S‖ < r ∧ change V a x = exp ℝ (s • S) := by
    intro x
    obtain ⟨s, _, h⟩ := wider (min x a) (max x b) (min_le_right _ _) (le_max_right _ _)
    exact ⟨s x, h x ⟨min_le_left _ _, le_max_left _ _⟩⟩
  choose τ hτ using all
  refine ⟨S, τ, hr, S0, fun x y xy => ?_, fun x => (hτ x).1, fun x y => ?_⟩
  · obtain ⟨s, mono, h⟩ := wider (min x a) (max y b) (min_le_right _ _) (le_max_right _ _)
    have mx : x ∈ Icc (min x a) (max y b) := ⟨min_le_left _ _, xy.le.trans (le_max_left _ _)⟩
    have my : y ∈ Icc (min x a) (max y b) := ⟨(min_le_left _ _).trans xy.le, le_max_left _ _⟩
    have ex := cancel sm S0 (hτ x).1 (h x mx).1 ((hτ x).2.symm.trans (h x mx).2)
    have ey := cancel sm S0 (hτ y).1 (h y my).1 ((hτ y).2.symm.trans (h y my).2)
    rw [ex, ey]
    exact mono mx my xy
  · have h1 : exp ℝ ((τ y - τ x) • S) * change V a x = change V a y := by
      rw [(hτ x).2, (hτ y).2, ← exp_add_smul, sub_add_cancel]
    calc change V x y = change V x y * (change V a x * change V x a) := by
          rw [change_mul, change_self, mul_one]
      _ = change V a y * change V x a := by rw [← mul_assoc, change_mul]
      _ = _ := by rw [← h1, mul_assoc, change_mul, change_self, mul_one]

omit [CompleteSpace A] in
/-- The numbers vary continuously with the reading. -/
theorem continuous_time (sm : Small A r δ) {S : A} (S0 : S ≠ 0) {τ : K → ℝ}
    (size : ∀ x, ‖τ x • S‖ < r) (h : ∀ x y, change V x y = exp ℝ ((τ y - τ x) • S)) :
    Continuous τ := by
  rw [Metric.continuous_iff']
  intro x ε he
  have Sp : 0 < ‖S‖ := norm_pos_iff.mpr S0
  have rp := sm.rpos
  obtain ⟨η, hη, fine⟩ := sm.fine (min (ε * ‖S‖) r) (by positivity)
  obtain ⟨θ, hθ, fr⟩ := e.frames η hη
  have c : Continuous fun y => f x y := e.cont.comp (by fun_prop : Continuous fun y : K => (x, y))
  have ev : ∀ᶠ y in 𝓝 x, f x y < θ := c.continuousAt.eventually_lt continuousAt_const (by rwa [e.zero])
  filter_upwards [ev] with y hy
  obtain ⟨w, hw, ew⟩ := fine _ (fr x y hy)
  have two : ‖(τ y - τ x) • S‖ < 2 * r := by
    rw [sub_smul]
    calc _ ≤ ‖τ y • S‖ + ‖τ x • S‖ := norm_sub_le _ _
      _ < _ := by linarith [size x, size y]
  have : w = (τ y - τ x) • S :=
    sm.one _ _ (by linarith [hw.trans_le (min_le_right _ _)]) two (by rw [ew, h])
  have b := hw.trans_le (min_le_left _ _)
  rw [this, norm_smul, Real.norm_eq_abs] at b
  exact lt_of_mul_lt_mul_right b Sp.le

end Even

omit [CompleteSpace A] [LinearOrder K] [TopologicalSpace K] in
/-- **Only the unit is free.** Two laws that give the same changes differ
    by a factor, and so do the differences of their numbers. -/
theorem unit {V : K → Aˣ} {r δ : ℝ} (sm : Small A r δ) {S T : A} (S0 : S ≠ 0) {τ σ : K → ℝ}
    (hτ : ∀ x, ‖τ x • S‖ < r) (hσ : ∀ x, ‖σ x • T‖ < r)
    (cτ : ∀ x y, change V x y = exp ℝ ((τ y - τ x) • S))
    (cσ : ∀ x y, change V x y = exp ℝ ((σ y - σ x) • T)) {a b : K} (ab : τ a ≠ τ b) :
    ∃ c : ℝ, c ≠ 0 ∧ T = c • S ∧ ∀ x y, τ y - τ x = c * (σ y - σ x) := by
  have two : ∀ {τ : K → ℝ} {S : A}, (∀ x, ‖τ x • S‖ < r) → ∀ x y, ‖(τ y - τ x) • S‖ < 2 * r := by
    intro τ S h x y
    rw [sub_smul]
    calc _ ≤ ‖τ y • S‖ + ‖τ x • S‖ := norm_sub_le _ _
      _ < _ := by linarith [h x, h y]
  have eq : ∀ x y, (τ y - τ x) • S = (σ y - σ x) • T := fun x y =>
    sm.one _ _ (two hτ x y) (two hσ x y) (by rw [← cτ, cσ])
  have n : τ b - τ a ≠ 0 := sub_ne_zero.mpr ab.symm
  have n' : σ b - σ a ≠ 0 := by
    intro z
    have := eq a b
    rw [z, zero_smul] at this
    exact (smul_ne_zero n S0) this
  have TS : T = ((τ b - τ a) / (σ b - σ a)) • S := by
    rw [div_eq_inv_mul, ← smul_smul, eq a b, smul_smul, inv_mul_cancel₀ n', one_smul]
  refine ⟨_, div_ne_zero n n', TS, fun x y => ?_⟩
  have := eq x y
  conv_rhs at this => rw [TS, smul_smul]
  rw [smul_left_injective ℝ S0 this]; ring

/-! ## Two parts, and nothing but the constraint -/

section Parts
open Matrix Emerge
open scoped Kronecker Matrix.Norms.Operator
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {K : Type*} [TopologicalSpace K]

/-- How different two readings are: how far the change from one to the other
    is from anything the two parts could do separately. It is read off the
    constraint, and frames on the parts do not alter it. -/
noncomputable def gapOf (V : K → unitaryGroup (m × n) ℂ) (x y : K) : ℝ := gap (V x * (V y)⁻¹)

/-- Conditions on a constraint, in which no time, order, number of a reading
    or law of change appears. -/
structure Timeless (V : K → unitaryGroup (m × n) ℂ) (δ : ℝ) : Prop where
  /-- Nearby readings are little different. -/
  cont : Continuous fun p : K × K => gapOf V p.1 p.2
  /-- Different readings differ. -/
  pos : ∀ {x y}, x ≠ y → 0 < gapOf V x y
  /-- Of any three readings one pair differs strictly most. -/
  ties : ∀ {x y z}, x ≠ y → y ≠ z → x ≠ z → Line.nearer (gapOf V) x y z ∨
    Line.nearer (gapOf V) y z x ∨ Line.nearer (gapOf V) z x y
  /-- A reading as different from x as from z is reached from x by the same
      change that leads on to z. -/
  halves : ∀ {x y z}, x ≠ z → gapOf V x y = gapOf V y z → V y * (V x)⁻¹ = V z * (V y)⁻¹
  /-- The frames have been chosen without jumps. -/
  frames : ∀ ε > 0, ∃ η > 0, ∀ x y, gapOf V x y < η →
    ‖((V y * (V x)⁻¹ : unitaryGroup (m × n) ℂ) : Matrix (m × n) (m × n) ℂ) - 1‖ < ε
  /-- The dial is short. -/
  short : ∀ x y, ‖((V y * (V x)⁻¹ : unitaryGroup (m × n) ℂ) : Matrix (m × n) (m × n) ℂ) - 1‖ < δ

theorem gap_one : gap (1 : unitaryGroup (m × n) ℂ) = 0 := by
  show joint _ = 0
  rw [joint_eq_zero]
  intro i j k l
  have kr : ∀ (i i' : m) (j j' : n), (1 : Matrix (m × n) (m × n) ℂ) (i, j) (i', j') =
      (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' := by
    intro i i' j j'
    rw [← one_kronecker_one]; rfl
  simp only [minor, realign, Matrix.of_apply, OneMemClass.coe_one, kr]
  ring

theorem gap_inv (u : unitaryGroup (m × n) ℂ) : gap u⁻¹ = gap u := content_star _

omit [TopologicalSpace K] in
theorem gapOf_symm (V : K → unitaryGroup (m × n) ℂ) (x y : K) : gapOf V x y = gapOf V y x := by
  unfold gapOf
  rw [← gap_inv, _root_.mul_inv_rev, inv_inv]

omit [TopologicalSpace K] in
theorem gapOf_self (V : K → unitaryGroup (m × n) ℂ) (x : K) : gapOf V x x = 0 := by
  unfold gapOf
  rw [mul_inv_cancel, gap_one]

omit [TopologicalSpace K] in
/-- **Frames on the parts, one for each reading, do not alter the
    difference of two readings.** Nor does a change of basis of the space
    of solutions. -/
theorem gapOf_frames (V : K → unitaryGroup (m × n) ℂ) (g : K → unitaryGroup (m × n) ℂ)
    (hg : ∀ k, g k ∈ locals m n) (W : unitaryGroup (m × n) ℂ) (x y : K) :
    gapOf (fun k => g k * V k * W) x y = gapOf V x y := by
  unfold gapOf
  have : g x * V x * W * (g y * V y * W)⁻¹ = g x * (V x * (V y)⁻¹) * (g y)⁻¹ := by group
  rw [this]
  exact gap_local _ (hg x) _ ((locals m n).inv_mem (hg y)) _

omit [DecidableEq m] [DecidableEq n] in
theorem content_continuous : Continuous (content : Matrix (m × n) (m × n) ℂ → ℝ) := by
  unfold content joint minor realign
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ =>
      Complex.continuous_normSq.comp ?_
  simp only [Matrix.of_apply]
  exact ((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)).sub
    ((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _))

/-- Small changes are small differences. -/
theorem small_gap : ∀ ε > 0, ∃ η > 0, ∀ u : unitaryGroup (m × n) ℂ,
    ‖(u : Matrix (m × n) (m × n) ℂ) - 1‖ < η → gap u < ε := by
  intro ε he
  have c := (content_continuous (m := m) (n := n)).continuousAt (x := 1)
  obtain ⟨η, h, b⟩ := Metric.continuousAt_iff.mp c ε he
  refine ⟨η, h, fun u hu => ?_⟩
  have := b (by rwa [dist_eq_norm])
  have z : content (1 : Matrix (m × n) (m × n) ℂ) = 0 := gap_one (m := m) (n := n)
  rw [z, dist_zero_right] at this
  exact (le_abs_self _).trans_lt this

theorem Timeless.steady {V : K → unitaryGroup (m × n) ℂ} {δ : ℝ} (T : Timeless V δ) :
    Line.Steady (· ≠ ·) (Line.nearer (gapOf V)) := by
  have nn : ∀ x y, 0 ≤ gapOf V x y := fun _ _ => joint_nonneg _
  have eq : ∀ x y, 0 < gapOf V x y ↔ x ≠ y := fun x y =>
    ⟨fun h e => by rw [e, gapOf_self] at h; exact lt_irrefl _ h, T.pos⟩
  have := Line.of_difference (gapOf V) T.cont (gapOf_symm V) nn
    (fun x y z h => by
      by_cases e : x = y
      · rw [e]
      · exact absurd h (T.pos e).ne')
    (fun x y z a b c => T.ties ((eq _ _).mp a) ((eq _ _).mp b) ((eq _ _).mp c))
  simpa only [eq] using this

omit [TopologicalSpace K] in
/-- The change between two readings, for unitaries. -/
theorem change_unit (V : K → unitaryGroup (m × n) ℂ) (x y : K) :
    change (fun k => unitary.toUnits (V k)) x y =
      ((V y * (V x)⁻¹ : unitaryGroup (m × n) ℂ) : Matrix (m × n) (m × n) ℂ) := by
  simp only [change, ← map_inv, ← map_mul]
  rfl

/-- **Time and Schrödinger's equation from a constraint without them.** On
    a dial without gaps, suppose a constraint on two parts satisfies the
    conditions `Timeless`. Then there are a Hermitian operator X that makes
    the parts interact and a number τ for each reading, such that the
    readings are related by exp(-i τ X). The numbers are continuous, fill
    an interval, and one reading is between two others by the constraint
    exactly when its number is. -/
theorem emerges (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∃ δ > 0, ∀ (K : Type*) [TopologicalSpace K] [PreconnectedSpace K]
      (V : K → unitaryGroup (m × n) ℂ) (a b : K), a ≠ b → Timeless V δ →
      ∃ (X : Matrix (m × n) (m × n) ℂ) (h : X.IsHermitian) (τ : K → ℝ), ¬ NoInteraction X ∧
        Continuous τ ∧ Function.Injective τ ∧ (range τ).OrdConnected ∧
        (∀ x y, V y = Emerge.law h (τ y - τ x) * V x) ∧
        ∀ x y z, Line.nearer (gapOf V) x y z ↔ Order.Btw τ x y z := by
  obtain ⟨r1, δ1, _, sm1⟩ := small (A := Matrix (m × n) (m × n) ℂ) 1 one_pos
  obtain ⟨β, hβ, flip⟩ : ∃ β > 0, ∀ S : Matrix (m × n) (m × n) ℂ, ‖S‖ < β → ‖star S‖ < 2 * r1 := by
    have c : ContinuousAt (star : Matrix (m × n) (m × n) ℂ → _) 0 := continuous_star.continuousAt
    obtain ⟨β, h, b⟩ := Metric.continuousAt_iff.mp c (2 * r1) (by linarith [sm1.rpos])
    refine ⟨β, h, fun S hS => ?_⟩
    have := b (by rwa [dist_zero_right] : dist S 0 < β)
    rwa [star_zero, dist_zero_right] at this
  obtain ⟨r, δ, hr, sm⟩ := small (A := Matrix (m × n) (m × n) ℂ) (min β (2 * r1) / 2)
    (by have := sm1.rpos; positivity)
  refine ⟨min δ 1, lt_min sm.dpos one_pos, fun K _ _ V a b ab T => ?_⟩
  obtain ⟨o, betw, _⟩ := T.steady.line
  letI := o
  have seen := small_gap (m := m) (n := n)
  have e : Even (gapOf V) (fun k => unitary.toUnits (V k)) δ :=
    { cont := T.cont
      symm := gapOf_symm V
      zero := gapOf_self V
      pos := T.pos
      wide := fun {x y z} h1 h2 => (betw x y z).mpr (Or.inl ⟨h1, h2⟩)
      halves := fun {x y z} h1 h2 h => by
        rw [change_unit, change_unit, T.halves (h1.trans h2).ne h]
      frames := fun ε he => by
        obtain ⟨η, hη, b⟩ := T.frames ε he
        exact ⟨η, hη, fun x y h => by rw [change_unit]; exact b x y h⟩
      seen := fun ε he => by
        obtain ⟨η, hη, b⟩ := seen ε he
        refine ⟨η, hη, fun x y h => ?_⟩
        rw [change_unit] at h
        rw [gapOf_symm]; exact b _ h
      short := fun x y => by
        have := T.short x y
        rw [change_unit]
        exact ⟨this.trans_le (min_le_left _ _), this.trans_le (min_le_right _ _)⟩ }
  obtain ⟨S, τ, S0, mono, size, eq⟩ : ∃ (S : Matrix (m × n) (m × n) ℂ) (τ : K → ℝ), S ≠ 0 ∧
      StrictMono τ ∧ (∀ x, ‖τ x • S‖ < r) ∧
      ∀ x y, change (fun k => unitary.toUnits (V k)) x y = exp ℝ ((τ y - τ x) • S) := by
    rcases lt_or_gt_of_ne ab with h | h
    · obtain ⟨S, τ, _, h0, h1, h2, h3⟩ := e.law sm h
      exact ⟨S, τ, h0, h1, h2, h3⟩
    · obtain ⟨S, τ, _, h0, h1, h2, h3⟩ := e.law sm h
      exact ⟨S, τ, h0, h1, h2, h3⟩
  have skew : star S = -S := by
    set c := τ b - τ a with hc
    have c0 : c ≠ 0 := sub_ne_zero.mpr fun h => ab (mono.injective h).symm
    have sz : ‖c • S‖ < min β (2 * r1) := by
      rw [hc, sub_smul]
      calc _ ≤ ‖τ b • S‖ + ‖τ a • S‖ := norm_sub_le _ _
        _ < _ := by linarith [size a, size b]
    have uni : exp ℝ (c • S) ∈ unitaryGroup (m × n) ℂ := by
      rw [hc, ← eq, change_unit]; exact Subtype.prop _
    have one : exp ℝ (star (c • S)) = exp ℝ (-(c • S)) := by
      have h1 : exp ℝ (star (c • S)) * exp ℝ (c • S) = 1 := by
        rw [← star_exp]; exact mem_unitaryGroup_iff'.mp uni
      have h2 : exp ℝ (c • S) * exp ℝ (-(c • S)) = 1 := by
        rw [← exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel, exp_zero]
      calc _ = exp ℝ (star (c • S)) * (exp ℝ (c • S) * exp ℝ (-(c • S))) := by rw [h2, mul_one]
        _ = _ := by rw [← mul_assoc, h1, one_mul]
    have := sm1.one _ _ (flip _ (sz.trans_le (min_le_left _ _)))
      (by rw [norm_neg]; exact sz.trans_le (min_le_right _ _)) one
    rw [star_smul, star_trivial, ← smul_neg] at this
    exact smul_right_injective _ c0 this
  have X : (Complex.I • S).IsHermitian := by
    show star (Complex.I • S) = _
    rw [star_smul, skew]; simp
  have turned : ∀ t, turn (Complex.I • S) t = exp ℝ (t • S) := by
    intro t
    unfold turn
    rw [smul_smul (-Complex.I)]; simp
  have rel : ∀ x y, V y = Emerge.law X (τ y - τ x) * V x := by
    intro x y
    have : V y * (V x)⁻¹ = Emerge.law X (τ y - τ x) := by
      apply Subtype.ext
      rw [← change_unit, eq]
      exact (turned _).symm
    rw [← this, inv_mul_cancel_right]
  have cont := e.continuous_time sm S0 size eq
  refine ⟨_, X, τ, fun free => ?_, cont, mono.injective, (isPreconnected_range cont).ordConnected, rel,
    fun x y z => ?_⟩
  · have loc := law_local X free (τ a - τ b)
    have : gapOf V a b = 0 := by
      unfold gapOf
      rw [rel b a, mul_inv_cancel_right]
      have := gap_local _ loc 1 (one_mem _) 1
      rwa [mul_one, mul_one, gap_one] at this
    exact absurd this (T.pos ab).ne'
  · rw [betw]
    show (x < y ∧ y < z) ∨ (z < y ∧ y < x) ↔ _
    simp only [Order.Btw, mono.lt_iff_lt]

/-- The numbers are a time: every solution changes with them by
    Schrödinger's equation. -/
theorem equation (X : Matrix (m × n) (m × n) ℂ) (φ : m × n → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => turn X t *ᵥ φ) ((-Complex.I) • (X *ᵥ (turn X t *ᵥ φ))) t := by
  have h : HasDerivAt (fun t : ℝ => turn X t) (((-Complex.I) • X) * turn X t) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • X) t
  have l : HasDerivAt (fun t : ℝ => turn X t *ᵥ φ) ((((-Complex.I) • X) * turn X t) *ᵥ φ) t := by
    let L : Matrix (m × n) (m × n) ℂ →L[ℝ] (m × n → ℂ) := LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ φ
        map_add' := fun M N => Matrix.add_mulVec M N φ
        map_smul' := fun c M => Matrix.smul_mulVec c M φ }
    exact L.hasFDerivAt.comp_hasDerivAt t h
  convert l using 1
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]

/-- **The converse.** Every law whose operator makes the parts interact
    satisfies the conditions on every short enough stretch of a dial. -/
theorem converse {X : Matrix (m × n) (m × n) ℂ} (h : X.IsHermitian) (inter : ¬ NoInteraction X)
    (δ : ℝ) (hδ : 0 < δ) : ∃ T > 0, ∀ (K : Type*) [TopologicalSpace K] (τ : K → ℝ), Continuous τ →
      Function.Injective τ → (∀ x, τ x ∈ Icc 0 T) → ∀ W : unitaryGroup (m × n) ℂ,
        Timeless (fun x => Emerge.law h (τ x) * W) δ := by
  obtain ⟨T1, p1, grow⟩ := gap_grows inter
  have tc : Continuous (turn X) := by
    unfold turn
    exact (exp_continuous (𝕂 := ℝ) (𝔸 := Matrix (m × n) (m × n) ℂ)).comp
      (continuous_id.smul continuous_const)
  have near : ∀ ε > 0, ∃ s > 0, ∀ t : ℝ, |t| < s → ‖turn X t - 1‖ < ε := by
    intro ε he
    obtain ⟨s, hs, b⟩ := Metric.continuousAt_iff.mp (tc.continuousAt (x := 0)) ε he
    refine ⟨s, hs, fun t ht => ?_⟩
    have := b (by rwa [dist_zero_right] : dist t 0 < s)
    rwa [turn_zero, dist_eq_norm] at this
  obtain ⟨s, hs, bs⟩ := near δ hδ
  refine ⟨min T1 (s/2), by positivity, fun K _ τ cont inj range W => ?_⟩
  set V := fun x => Emerge.law h (τ x) * W with hV
  have ch : ∀ x y, V y * (V x)⁻¹ = Emerge.law h (τ y - τ x) := by
    intro x y
    simp only [hV]
    rw [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left, law_block]
  have g : ∀ x y, gapOf V x y = content (turn X |τ x - τ y|) := by
    intro x y
    unfold gapOf
    rw [ch, ← law_block, gap_law]
  have mem : ∀ x y, |τ x - τ y| ∈ Icc 0 T1 := fun x y => by
    have a := range x; have b := range y
    have := min_le_left T1 (s/2)
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩⟩
  have lt : ∀ x y z w, gapOf V x y < gapOf V z w ↔ |τ x - τ y| < |τ z - τ w| := fun x y z w => by
    rw [g, g]; exact grow.lt_iff_lt (mem _ _) (mem _ _)
  have nb : ∀ x y z, Line.nearer (gapOf V) x y z ↔ Order.Btw τ x y z := fun x y z => by
    unfold Line.nearer
    rw [lt, lt, Order.btw_iff]
  constructor
  · simp only [g]
    exact content_continuous.comp (tc.comp (continuous_abs.comp
      ((cont.comp continuous_fst).sub (cont.comp continuous_snd))))
  · intro x y xy
    have := (lt x x x y).mpr (by
      rw [sub_self, abs_zero]; exact abs_pos.mpr (sub_ne_zero.mpr fun e => xy (inj e)))
    rwa [gapOf_self] at this
  · intro x y z xy yz xz
    simp only [nb, Order.Btw]
    have a := lt_or_gt_of_ne fun e => xy (inj e)
    have b := lt_or_gt_of_ne fun e => yz (inj e)
    have c := lt_or_gt_of_ne fun e => xz (inj e)
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp [a, b, c]
  · intro x y z xz e
    rw [g, g] at e
    have := grow.injOn (mem _ _) (mem _ _) e
    rw [ch, ch]
    congr 1
    rcases abs_eq_abs.mp this with h | h
    · linarith
    · exact absurd (inj (by linarith)) xz
  · intro ε he
    obtain ⟨s', hs', b⟩ := near ε he
    have q : min T1 s' ∈ Icc 0 T1 := ⟨by positivity, min_le_left _ _⟩
    refine ⟨content (turn X (min T1 s')), ?_, fun x y hxy => ?_⟩
    · have := grow ⟨le_refl _, p1.le⟩ q (by positivity : (0:ℝ) < min T1 s')
      exact lt_of_le_of_lt (joint_nonneg _) this
    · rw [g] at hxy
      have := (grow.lt_iff_lt (mem _ _) q).mp hxy
      rw [ch]
      refine b _ ?_
      rw [abs_sub_comm]
      exact this.trans_le (min_le_right _ _)
  · intro x y
    rw [ch]
    refine bs _ ?_
    have a := range x; have b := range y
    have := min_le_right T1 (s/2)
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩)
      (by linarith : s/2 < s)
end Parts

#print axioms small
#print axioms root
#print axioms Even.middle
#print axioms Even.cell
#print axioms Even.reach
#print axioms Even.segment
#print axioms Even.law
#print axioms Even.continuous_time
#print axioms unit
#print axioms gapOf_symm
#print axioms gapOf_frames
#print axioms small_gap
#print axioms Timeless.steady
#print axioms emerges
#print axioms equation
#print axioms converse
end Law
