import Drift

/- A universe with a positive cosmological constant, in the time of clocks that are carried along with it. It has finitely many places. At every place there is a size and there may be any other quantities: the rest of the metric, fields, matter. Nothing is assumed about the energy operator. -/
namespace Hubble
open Kasner MeasureTheory Filter Metric Flight Founded Drift
open scoped Topology InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All sizes in `A` grow by the same factor, all else stays. The quantities in `A` are the logarithms of the sizes. -/
def up (A : Finset I) : I → ℝ := fun i => if i ∈ A then 1 else 0

/-- When all sizes grow by the factor `exp s`, `F` grows by the factor `exp (m s)`. -/
def Scales (F : (I → ℝ) → ℝ) (u : I → ℝ) (m : ℝ) : Prop := ∀ y s, F (y + s • u) = Real.exp (m * s) * F y

/-- `F` grows at most as `exp (m s)`, from every bounded region. -/
def Grows (F : (I → ℝ) → ℝ) (u : I → ℝ) (m : ℝ) : Prop := ∀ r : ℝ, ∃ T K : ℝ, 0 ≤ K ∧ ∀ s, T ≤ s → ∀ y, ‖y‖ ≤ r → |F (y + s • u)| ≤ K * Real.exp (m * s)

variable {F G : (I → ℝ) → ℝ} {u : I → ℝ} {m n : ℝ}

omit [DecidableEq I] in
theorem Scales.grows (h : Scales F u m) (c : Continuous F) : Grows F u m := fun r => by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : I → ℝ) r).exists_bound_of_continuousOn c.continuousOn
  refine ⟨0, |K|, abs_nonneg _, fun s _ y hy => ?_⟩
  rw [h, abs_mul, Real.abs_exp, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hK y (by rwa [mem_closedBall, dist_zero_right])).trans (le_abs_self _)) (Real.exp_pos _).le

omit [Fintype I] in
theorem Scales.rise (h : Scales F u m) (i : I) : Scales (rise i F) u m := fun y s => by
  unfold Drift.rise
  rw [← deriv_const_mul_field]
  congr 1
  ext t
  rw [show y + s • u + t • dir i = y + t • dir i + s • u by abel, h]

omit [DecidableEq I] in
theorem Grows.mono (h : Grows F u m) (l : m ≤ n) : Grows F u n := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  refine ⟨max T 0, K, K0, fun s hs y hy => (b s ((le_max_left _ _).trans hs) y hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) K0)⟩
  exact mul_le_mul_of_nonneg_right l ((le_max_right _ _).trans hs)

omit [DecidableEq I] in
theorem Grows.add (h : Grows F u m) (h' : Grows G u m) : Grows (fun x => F x + G x) u m := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  obtain ⟨T', K', K0', b'⟩ := h' r
  refine ⟨max T T', K + K', by positivity, fun s hs y hy => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (b s ((le_max_left _ _).trans hs) y hy) (b' s ((le_max_right _ _).trans hs) y hy)

omit [DecidableEq I] in
theorem Grows.mul (h : Grows F u m) (h' : Grows G u n) : Grows (fun x => F x * G x) u (m + n) := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  obtain ⟨T', K', K0', b'⟩ := h' r
  refine ⟨max T T', K * K', by positivity, fun s hs y hy => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (b s ((le_max_left _ _).trans hs) y hy) (b' s ((le_max_right _ _).trans hs) y hy) (abs_nonneg _) (by positivity)

omit [DecidableEq I] in
theorem Grows.zero : Grows (fun _ : I → ℝ => (0 : ℝ)) u m := fun _ => ⟨0, 0, le_rfl, fun _ _ _ _ => by simp⟩

omit [DecidableEq I] in
theorem Grows.times (z : ℝ) (h : Grows F u m) : Grows (fun x => z * F x) u m := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  exact ⟨T, |z| * K, by positivity, fun s hs y hy => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (b s hs y hy) (abs_nonneg _)⟩

omit [DecidableEq I] in
theorem Grows.sum {A : Type*} (s : Finset A) {F : A → (I → ℝ) → ℝ} (h : ∀ a, Grows (F a) u m) : Grows (fun x => ∑ a ∈ s, F a x) u m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Grows.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

omit [DecidableEq I] in
/-- What shrinks with the size dies out. -/
theorem Grows.dies (h : Grows F u m) (m0 : m < 0) : Dies F u := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  refine ⟨max T 1, K * (2 / m) ^ 2, by positivity, fun s hs y hy => (b s ((le_max_left _ _).trans hs) y hy).trans ?_⟩
  have s1 : 0 < s := by linarith [(le_max_right T 1).trans hs]
  have m1 : 0 < m ^ 2 := by nlinarith
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K0
  have e := Real.add_one_le_exp (-(m * s) / 2)
  have ms : 0 < -(m * s) / 2 := by nlinarith
  have q : (-(m * s) / 2) ^ 2 ≤ Real.exp (-(m * s) / 2) ^ 2 := pow_le_pow_left₀ ms.le (by linarith) 2
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(m * s) / 2) = -(m * s) by push_cast; ring, Real.exp_neg] at q
  rw [le_div_iff₀ (by positivity), div_pow, le_div_iff₀ m1]
  have := mul_le_mul_of_nonneg_right q (Real.exp_pos (m * s)).le
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
  nlinarith

omit [DecidableEq I] in
/-- It does not matter how fast one goes. -/
theorem faster (h : Dies F u) {v : ℝ} (v0 : 0 < v) : Dies F (v • u) := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  refine ⟨T / v, K / v ^ 2, by positivity, fun t ht y hy => ?_⟩
  have := b (t * v) ((div_le_iff₀ v0).mp ht) y hy
  rw [smul_smul]
  refine this.trans (le_of_eq ?_)
  rw [mul_pow, div_div, mul_comm (v ^ 2)]

/-- **The universe.** `A` are the logarithms of the sizes of its places. The constraint has the factors `P` for the momenta, and the energies: `Λ` times the volume, `G₁` that grows as a size (the curvature of space, whatever its sign and shape, and the slopes of the fields), `G₀` that stays (matter at rest), and `D` that dies out (radiation and all that thins out).
    `L` are the quantities whose momenta make radiation: `G₁` and `G₀` do not depend on them. All other factors go as one over the volume. -/
structure Universe (A L : Finset I) (p Λ : ℝ) (P : I → I → (I → ℝ) → ℝ) (G₁ G₀ D : (I → ℝ) → ℝ) : Prop where
  some : A.Nonempty
  apart : ∀ i ∈ L, i ∉ A
  pos : 0 < p
  lam : 0 < Λ
  even : ∀ i j x, P i j x = P j i x
  factor : ∀ i j, ContDiff ℝ 1 (P i j)
  curve : ContDiff ℝ 2 G₁
  rest : ContDiff ℝ 2 G₀
  cont : Continuous D
  size : ∀ a ∈ A, ∀ j x, P a j x = if a = j then p * Real.exp (-3 * x a) else 0
  heavy : ∀ i j, i ∉ A → j ∉ A → ¬(i ∈ L ∧ j ∈ L) → Scales (P i j) (up A) (-3)
  light : ∀ i ∈ L, ∀ j ∈ L, Scales (P i j) (up A) (-1)
  curves : Scales G₁ (up A) 1
  rests : Scales G₀ (up A) 0
  alone₁ : ∀ i ∈ L, ∀ x, rise i G₁ x = 0
  alone₀ : ∀ i ∈ L, ∀ x, rise i G₀ x = 0
  thins : Dies D (up A)

/-- All energies together. -/
noncomputable def energy (A : Finset I) (Λ : ℝ) (G₁ G₀ D : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ := Λ * ∑ a ∈ A, Real.exp (3 * x a) + G₁ x + G₀ x + D x

variable {A L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ D : (I → ℝ) → ℝ}

omit [Fintype I] in
theorem rise_of {z : ℝ} {i : I} {x : I → ℝ} (h : HasDerivAt (fun s : ℝ => F (x + s • dir i)) z 0) : rise i F x = z := h.deriv

omit [Fintype I] in
theorem coord (a i : I) (x : I → ℝ) : HasDerivAt (fun s : ℝ => (x + s • dir i) a) (dir i a) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dir i a)).const_add (x a)

omit [Fintype I] in
theorem dir_at (i a : I) : dir i a = if a = i then (1 : ℝ) else 0 := by unfold dir; rw [Pi.single_apply]

section parts
variable (a₀ : I)

/-- The part of the phase below the volume. -/
def tail (G₁ G₀ : (I → ℝ) → ℝ) (a₀ : I) (x : I → ℝ) : ℝ := G₁ x + x a₀ * G₀ x

omit [DecidableEq I] in
theorem tail_smooth (h₁ : ContDiff ℝ 2 G₁) (h₀ : ContDiff ℝ 2 G₀) : ContDiff ℝ 2 (tail G₁ G₀ a₀) := h₁.add ((contDiff_apply ℝ ℝ a₀).mul h₀)

theorem tail_rise (h₁ : ContDiff ℝ 2 G₁) (h₀ : ContDiff ℝ 2 G₀) (i : I) (x : I → ℝ) : rise i (tail G₁ G₀ a₀) x = rise i G₁ x + (dir i a₀ * G₀ x + x a₀ * rise i G₀ x) := by
  have := (rises (h₁.differentiable one_le_two) i x).fun_add ((coord a₀ i x).fun_mul (rises (h₀.differentiable one_le_two) i x))
  simp only [zero_smul, add_zero] at this
  exact rise_of this

theorem tail_rise_rise (h₁ : ContDiff ℝ 2 G₁) (h₀ : ContDiff ℝ 2 G₀) (i j : I) (x : I → ℝ) : rise i (rise j (tail G₁ G₀ a₀)) x = rise i (rise j G₁) x + (dir j a₀ * rise i G₀ x + (dir i a₀ * rise j G₀ x + x a₀ * rise i (rise j G₀) x)) := by
  rw [show rise j (tail G₁ G₀ a₀) = fun x => rise j G₁ x + (dir j a₀ * G₀ x + x a₀ * rise j G₀ x) from funext (tail_rise a₀ h₁ h₀ j)]
  have := (rises ((rise_smooth (m := 1) h₁ j).differentiable le_rfl) i x).fun_add (((rises (h₀.differentiable one_le_two) i x).const_mul (dir j a₀)).fun_add ((coord a₀ i x).fun_mul (rises ((rise_smooth (m := 1) h₀ j).differentiable le_rfl) i x)))
  simp only [zero_smul, add_zero] at this
  exact rise_of this

/-- The logarithm of a size grows slower than every power of the size. -/
theorem log_grows (h : a₀ ∈ A) : Grows (fun x => x a₀) (up A) 1 := fun r => by
  refine ⟨0, |r| + 1, by positivity, fun s s0 y hy => ?_⟩
  show |y a₀ + s * up A a₀| ≤ _
  rw [up, if_pos h, mul_one, one_mul]
  have a := (norm_le_pi_norm y a₀).trans (hy.trans (le_abs_self r))
  rw [Real.norm_eq_abs] at a
  have e := Real.add_one_le_exp s
  have b := abs_add_le (y a₀) s
  rw [abs_of_nonneg s0] at b
  nlinarith [abs_nonneg r]

end parts

namespace Universe
variable (c : Universe A L p Λ P G₁ G₀ D)
include c

/-- All factors shrink at least as one over the size. -/
theorem factors (i j : I) (h : ¬(i ∈ L ∧ j ∈ L)) : Scales (P i j) (up A) (-3) := by
  have one : ∀ i ∈ A, ∀ j, Scales (P i j) (up A) (-3) := fun i hi j y s => by
    rw [c.size i hi, c.size i hi]
    split_ifs with e
    · show p * Real.exp (-3 * (y i + s * up A i)) = _
      rw [up, if_pos hi, mul_one, mul_add, Real.exp_add]; ring
    · rw [mul_zero]
  by_cases hi : i ∈ A
  · exact one i hi j
  by_cases hj : j ∈ A
  · intro y s; rw [c.even i j, c.even i j]; exact one j hj i y s
  exact c.heavy i j hi hj h

theorem grows (i j : I) : Grows (P i j) (up A) (-1) := by
  by_cases h : i ∈ L ∧ j ∈ L
  · exact (c.light i h.1 j h.2).grows (c.factor i j).continuous
  · exact ((c.factors i j h).grows (c.factor i j).continuous).mono (by norm_num)

theorem grows' (i j k : I) : Grows (rise k (P i j)) (up A) (-1) := by
  have r : Continuous (rise k (P i j)) := (rise_smooth (m := 0) (c.factor i j) k).continuous
  by_cases h : i ∈ L ∧ j ∈ L
  · exact ((c.light i h.1 j h.2).rise k).grows r
  · exact (((c.factors i j h).rise k).grows r).mono (by norm_num)

variable {a₀ : I} (h₀ : a₀ ∈ A)
include h₀

theorem tail_grows (j : I) : Grows (rise j (tail G₁ G₀ a₀)) (up A) 1 := by
  rw [show rise j (tail G₁ G₀ a₀) = _ from funext (tail_rise a₀ c.curve c.rest j)]
  refine ((c.curves.rise j).grows (rise_smooth (m := 1) c.curve j).continuous).add (((c.rests.grows c.rest.continuous).mono zero_le_one).times _ |>.add ?_)
  have := (log_grows a₀ h₀).mul ((c.rests.rise j).grows (rise_smooth (m := 1) c.rest j).continuous)
  rwa [add_zero] at this

theorem tail_grows' (i j : I) : Grows (rise i (rise j (tail G₁ G₀ a₀))) (up A) 1 := by
  rw [show rise i (rise j (tail G₁ G₀ a₀)) = _ from funext (tail_rise_rise a₀ c.curve c.rest i j)]
  refine (((c.curves.rise j).rise i).grows (rise_smooth (m := 0) (rise_smooth (m := 1) c.curve j) i).continuous).add ((((c.rests.rise i).grows (rise_smooth (m := 1) c.rest i).continuous).mono zero_le_one).times _ |>.add ((((c.rests.rise j).grows (rise_smooth (m := 1) c.rest j).continuous).mono zero_le_one).times _ |>.add ?_))
  have := (log_grows a₀ h₀).mul (((c.rests.rise j).rise i).grows (rise_smooth (m := 0) (rise_smooth (m := 1) c.rest j) i).continuous)
  rwa [add_zero] at this

theorem tail_alone {j : I} (hj : j ∈ L) (x : I → ℝ) : rise j (tail G₁ G₀ a₀) x = 0 := by
  have n : a₀ ≠ j := fun e => c.apart j hj (e ▸ h₀)
  rw [tail_rise a₀ c.curve c.rest, c.alone₁ j hj, c.alone₀ j hj, dir_at, if_neg n]; ring

/-- One term of the velocity. -/
theorem term (i j : I) : Grows (fun x => P i j x * rise j (tail G₁ G₀ a₀) x) (up A) (-2) := by
  by_cases h : j ∈ L
  · simp only [c.tail_alone h₀ h, mul_zero]; exact Grows.zero
  · have := ((c.factors i j fun q => h q.2).grows (c.factor i j).continuous).mul (c.tail_grows h₀ j)
    rwa [show (-3 : ℝ) + 1 = -2 by norm_num] at this

theorem term' (i j : I) : Grows (fun x => rise i (P i j) x * rise j (tail G₁ G₀ a₀) x + P i j x * rise i (rise j (tail G₁ G₀ a₀)) x) (up A) (-2) := by
  by_cases h : j ∈ L
  · rw [show rise j (tail G₁ G₀ a₀) = fun _ => 0 from funext (c.tail_alone h₀ h)]
    have : ∀ x : I → ℝ, rise i (fun _ => (0 : ℝ)) x = 0 := fun x => deriv_const _ _
    simp only [this, mul_zero, add_zero]; exact Grows.zero
  · have q := c.factors i j fun q => h q.2
    have a := ((q.rise i).grows (rise_smooth (m := 0) (c.factor i j) i).continuous).mul (c.tail_grows h₀ j)
    have b := (q.grows (c.factor i j).continuous).mul (c.tail_grows' h₀ i j)
    rw [show (-3 : ℝ) + 1 = -2 by norm_num] at a b
    exact a.add b

omit h₀ c in
/-- The phase of the wave: the volume, and the part below it. -/
noncomputable def _root_.Hubble.wave (A : Finset I) (G₁ G₀ : (I → ℝ) → ℝ) (a₀ : I) (s v : ℝ) (x : I → ℝ) : ℝ := -s * ∑ a ∈ A, Real.exp (3 * x a) + -(1 / v) * tail G₁ G₀ a₀ x

omit h₀ in
theorem wave_smooth (s v : ℝ) : ContDiff ℝ 2 (Hubble.wave A G₁ G₀ a₀ s v) :=
  (contDiff_const.mul (ContDiff.sum fun a _ => Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ a)))).add (contDiff_const.mul (tail_smooth a₀ c.curve c.rest))

omit h₀ in
theorem wave_rise (s v : ℝ) (j : I) (x : I → ℝ) : rise j (Hubble.wave A G₁ G₀ a₀ s v) x = -(3 * s) * (if j ∈ A then Real.exp (3 * x j) else 0) + -(1 / v) * rise j (tail G₁ G₀ a₀) x := by
  have e : ∀ a, HasDerivAt (fun t : ℝ => Real.exp (3 * (x + t • dir j) a)) (Real.exp (3 * x a) * (3 * dir j a)) 0 := fun a => by
    have := ((coord a j x).const_mul 3).exp
    simp only [zero_smul, add_zero] at this
    exact this
  have := ((HasDerivAt.fun_sum (u := A) fun a _ => e a).const_mul (-s)).fun_add ((rises ((tail_smooth a₀ c.curve c.rest).differentiable one_le_two) j x).const_mul (-(1 / v)))
  refine (rise_of this).trans ?_
  congr 1
  simp only [dir_at, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs <;> ring

omit h₀ in
/-- The volume only drives the sizes, all in the same way. -/
theorem volume (i : I) (x : I → ℝ) : ∑ j, P i j x * (if j ∈ A then Real.exp (3 * x j) else 0) = if i ∈ A then p else 0 := by
  have e : ∀ j, P i j x * (if j ∈ A then Real.exp (3 * x j) else 0) = if i = j then (if i ∈ A then p else 0) else 0 := fun j => by
    by_cases q : i = j
    · subst q
      rw [if_pos rfl]
      split_ifs with h
      · rw [c.size i h, if_pos rfl, mul_assoc, ← Real.exp_add]; simp
      · rw [mul_zero]
    · rw [if_neg q]
      split_ifs with h
      · rw [c.even i j, c.size j h, if_neg fun e => q e.symm, zero_mul]
      · rw [mul_zero]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

omit h₀ in
theorem driven (s v : ℝ) (i : I) (x : I → ℝ) : drive P (Hubble.wave A G₁ G₀ a₀ s v) i x = -(3 * s) * (if i ∈ A then p else 0) + -(1 / v) * ∑ j, P i j x * rise j (tail G₁ G₀ a₀) x := by
  unfold drive
  rw [← c.volume i x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c.wave_rise]; ring

omit h₀ in
theorem driven_rise (s v : ℝ) (i : I) (x : I → ℝ) : rise i (drive P (Hubble.wave A G₁ G₀ a₀ s v) i) x = -(1 / v) * ∑ j, (rise i (P i j) x * rise j (tail G₁ G₀ a₀) x + P i j x * rise i (rise j (tail G₁ G₀ a₀)) x) := by
  rw [show drive P (Hubble.wave A G₁ G₀ a₀ s v) i = _ from funext (c.driven s v i)]
  have t := tail_smooth a₀ c.curve c.rest
  have := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (rises ((c.factor i j).differentiable le_rfl) i x).fun_mul (rises ((rise_smooth (m := 1) t j).differentiable le_rfl) i x)).const_mul (-(1 / v))
  simp only [zero_smul, add_zero] at this
  exact rise_of (this.const_add _)

/-- What the energies below the volume add up to when all sizes grow. -/
theorem euler (x : I → ℝ) : ∑ a ∈ A, rise a (tail G₁ G₀ a₀) x = G₁ x + G₀ x := by
  have t := (tail_smooth a₀ c.curve c.rest).differentiable one_le_two
  have l : HasDerivAt (fun s : ℝ => x + s • up A) (up A) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (up A)).const_add x
  have f : HasFDerivAt (tail G₁ G₀ a₀) (fderiv ℝ (tail G₁ G₀ a₀) x) (x + (0 : ℝ) • up A) := by rw [zero_smul, add_zero]; exact (t x).hasFDerivAt
  have a := f.comp_hasDerivAt 0 l
  have b : HasDerivAt (fun s : ℝ => Real.exp (1 * s) * G₁ x + (x a₀ + s) * G₀ x) (Real.exp (1 * 0) * (1 * 1) * G₁ x + 1 * G₀ x) 0 := ((((hasDerivAt_id (0 : ℝ)).const_mul 1).exp).mul_const _).fun_add (((hasDerivAt_id (0 : ℝ)).const_add _).mul_const _)
  have e := a.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    show G₁ (x + s • up A) + (x a₀ + s * up A a₀) * G₀ (x + s • up A) = _
    rw [c.curves, c.rests, up, if_pos h₀]; simp))
  have u : up A = ∑ a ∈ A, dir a := by
    ext i; rw [Finset.sum_apply]; simp only [dir_at, up, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl fun a _ => rise_at t a x, ← map_sum, ← u, e]; simp

omit h₀ in
theorem slowed {s v : ℝ} (hv : v = 6 * p * s) (i : I) : (fun x => 2 * drive P (Hubble.wave A G₁ G₀ a₀ s v) i x + (v • up A) i) = fun x => (-(2 / v)) * ∑ j, P i j x * rise j (tail G₁ G₀ a₀) x := funext fun x => by
  rw [c.driven]; show _ + v * up A i = _
  unfold up; split_ifs
  · rw [hv]; ring
  · ring

/-- All sizes grow at one rate. What differs from it shrinks. -/
theorem even_grows {s v : ℝ} (hv : v = 6 * p * s) (i : I) : Grows (fun x => 2 * drive P (Hubble.wave A G₁ G₀ a₀ s v) i x + (v • up A) i) (up A) (-2) := by
  rw [c.slowed hv]; exact (Grows.sum Finset.univ fun j => c.term h₀ i j).times _

theorem even_grows' (s v : ℝ) (i : I) : Grows (rise i (drive P (Hubble.wave A G₁ G₀ a₀ s v) i)) (up A) (-2) := by
  rw [show rise i (drive P (Hubble.wave A G₁ G₀ a₀ s v) i) = _ from funext (c.driven_rise s v i)]
  exact (Grows.sum Finset.univ fun j => c.term' h₀ i j).times _

/-- The energies balance, up to what shrinks. -/
theorem balance {s v : ℝ} (v0 : 0 < v) (hv : v = 6 * p * s) (hs : Λ = 9 * p * s ^ 2) (x : I → ℝ) :
    energy A Λ G₁ G₀ D x - ∑ i, rise i (Hubble.wave A G₁ G₀ a₀ s v) x * drive P (Hubble.wave A G₁ G₀ a₀ s v) i x = D x + (-(1 / v ^ 2)) * ∑ i, rise i (tail G₁ G₀ a₀) x * ∑ j, P i j x * rise j (tail G₁ G₀ a₀) x := by
  have q : ∀ i, rise i (Hubble.wave A G₁ G₀ a₀ s v) x * drive P (Hubble.wave A G₁ G₀ a₀ s v) i x = (if i ∈ A then 9 * p * s ^ 2 * Real.exp (3 * x i) + 6 * p * s / v * rise i (tail G₁ G₀ a₀) x else 0) + 1 / v ^ 2 * (rise i (tail G₁ G₀ a₀) x * ∑ j, P i j x * rise j (tail G₁ G₀ a₀) x) := fun i => by
    rw [c.driven, c.wave_rise]
    split_ifs with h
    · have : ∑ j, P i j x * rise j (tail G₁ G₀ a₀) x = p * Real.exp (-3 * x i) * rise i (tail G₁ G₀ a₀) x := by
        simp only [c.size i h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [this]
      have e : Real.exp (3 * x i) * Real.exp (-3 * x i) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (3 * s / v * p * rise i (tail G₁ G₀ a₀) x) * e
    · ring
  rw [Finset.sum_congr rfl fun i _ => q i, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c.euler h₀, ← hv, div_self v0.ne', ← hs]
  unfold energy; ring

theorem rest_grows (v : ℝ) : Grows (fun x => (-(1 / v ^ 2)) * ∑ i, rise i (tail G₁ G₀ a₀) x * ∑ j, P i j x * rise j (tail G₁ G₀ a₀) x) (up A) (-1) := by
  refine (Grows.sum Finset.univ fun i => ?_).times _
  have := (c.tail_grows h₀ i).mul (Grows.sum Finset.univ fun j => c.term h₀ i j)
  rwa [show (1 : ℝ) + -2 = -1 by norm_num] at this

/-- **The universe carries a wave along.** All sizes grow at the constant rate that Einstein's equations give for `Λ`, and everything else dies out behind it. -/
theorem carries {s v : ℝ} (v0 : 0 < v) (hv : v = 6 * p * s) (hs : Λ = 9 * p * s ^ 2) : Carries P (energy A Λ G₁ G₀ D) (Hubble.wave A G₁ G₀ a₀ s v) (v • up A) where
  factor i j := faster ((c.grows i j).dies (by norm_num)) v0
  factor' i j := faster ((c.grows' i j i).dies (by norm_num)) v0
  even i := faster ((c.even_grows h₀ hv i).dies (by norm_num)) v0
  even' i := faster ((c.even_grows' h₀ s v i).dies (by norm_num)) v0
  rest := by
    rw [show (fun x => energy A Λ G₁ G₀ D x - ∑ i, rise i (Hubble.wave A G₁ G₀ a₀ s v) x * drive P (Hubble.wave A G₁ G₀ a₀ s v) i x) = _ from funext (c.balance h₀ v0 hv hs)]
    exact faster (c.thins.add ((c.rest_grows h₀ v).dies (by norm_num))) v0

omit h₀ in
/-- An energy that is the same everywhere is like matter at rest. -/
theorem more (E : ℝ) : Universe A L p Λ P G₁ (fun x => G₀ x + E) D :=
  { c with
    rest := c.rest.add contDiff_const
    rests := fun y s => by show G₀ (y + s • up A) + E = _ * (G₀ y + E); rw [c.rests, zero_mul, Real.exp_zero, one_mul, one_mul]
    alone₀ := fun i hi x => by
      have := (rises (c.rest.differentiable one_le_two) i x).add_const E
      exact (rise_of this).trans (c.alone₀ i hi x) }

end Universe

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J}

/-- **Time in a universe with a positive cosmological constant**, in the time of clocks that are carried along with it. There is an energy operator. Whichever one takes, there are states that never change, and in each of them almost every question with two or more "yes" states tells time and law, for ever. -/
theorem emerges (dense : DenseRange j) (c : Universe A L p Λ P G₁ G₀ D) : Emerges j (flux P (energy A Λ G₁ G₀ D)) := by
  obtain ⟨a₀, h₀⟩ := c.some
  have s0 : 0 < Λ / (9 * p) := div_pos c.lam (by linarith [c.pos])
  have hs : Λ = 9 * p * √(Λ / (9 * p)) ^ 2 := by rw [Real.sq_sqrt s0.le]; field_simp [c.pos.ne']
  have v0 : 0 < 6 * p * √(Λ / (9 * p)) := mul_pos (by linarith [c.pos]) (Real.sqrt_pos.mpr s0)
  refine Drift.emerges dense c.even c.factor ?_ (c.wave_smooth (a₀ := a₀) _ _) (fun e => ?_) (c.carries h₀ v0 rfl hs)
  · exact (((continuous_const.mul (continuous_finset_sum _ fun a _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))).add c.curve.continuous).add c.rest.continuous).add c.cont
  · have := congrFun e a₀
    rw [Pi.smul_apply, up, if_pos h₀, smul_eq_mul, mul_one] at this
    exact v0.ne' this

#print axioms Universe.carries
#print axioms emerges
end Hubble
