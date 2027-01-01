import Localgravity
import Contained
import Allrules
import Mathlib.Analysis.Normed.Algebra.Exponential

/- **States of gravity in which the body at each place gets older by its own age, with nothing given but the numbers of the example.**

`Localgravity` makes states that obey the equation of gravity at each of finitely many places, if the places do not act on one another. `Contained` shows that such states tell time along a history. There the history and the packet are given (`tells_time` below). Here both are made, so that the theorems at the end have no hypothesis about a history, a packet or a state.

**What is proved.**
1. The metric at each place has nothing beside the diagonal, and the three lengths there are `exp (b x s a)`. There is no curvature. For any smooth lapse `N`, which may be different at each place, the equations of `Story` for `b` and the momenta `k` are enough for Hamilton's equations of all places (`story_moves`). The slopes of the lapse give no force, because the rule of every place is true along the history (`force_apart`).
2. The momentum of each such history at the start is the momentum of a wave of `Localgravity`. The numbers of this wave are `σ = (k 0 - k 1, k 1 - k 2)`, and its direction is given by the sign of `∑ k` (`start_fits`). The third number comes out right because the rule is true (`third`). So all exponents of Kasner with `∑ p² = (∑ p)²` and `∑ p ≠ 0` can be reached.
3. For each such history with `Λ ≥ 0` and `∑ k ≠ 0` at the start, and for each content `f` that is not zero, there are a packet and numbers `K₀` and `E` such that for every `K ≥ K₀` there is a state that obeys the equation of every place. Its answer at the start is not zero and has the direction of `f` up to a phase and `E / √K`. Its answer at the moment `t` is the product over the places of `exp (- i τ x t H x)` on the answer at the start, with the relative error `E / √K` (`story_age`, and `Ages` for the exact statement). `τ x t` is the integral of the lapse at `x`, which is the time that relativity gives to a body at rest there.
4. Three examples in which the history is written out. Each place has its own exponents, its own start and its own pace `ν x`.
   - `places_age`: Kasner's space, the lapse is `ν x √det`. The ages are written out in `kasner_age`.
   - `paces_age`: Kasner's space, the lapse is the constant number `ν x`. The age at `x` is `ν x t`. Space at a place may also contract towards its singularity, and the history stops before it.
   - `growing_age`: space that grows at a constant rate because of a cosmological constant. The age at `x` is `ν x t`.

**The ages of two places.** With a constant lapse the ratio of the ages is the ratio of the `ν` (`ages_ratio`). With the lapse `ν x √det` this is false: for the same exponents and the same start, twice the pace gives `exp (P ν t) + 1` times the age and not two times (`twice_pace`), because the volume of a cell also changes at its own pace. What is true there is that the place with the larger `ν` gets older faster (`ages_differ`).

**Entangled bodies.** `f` is any content of all places together. It does not have to be a product over the places. The amplitude of the levels `b` gets the phase `- ∑ τ x * l x (b x)` (`aged_at`), for each `b`, also if the bodies at different places are entangled.

**What this does not show.** The places do not act on one another, there is no curvature, and the momentum rules are left out. So this is an example and not a lattice that stands for the space of general relativity. The metric along the history has nothing beside the diagonal. The energies of the bodies are constant numbers, and the bodies do not act back on the history in this order. The pace at each place is a choice of the lapse. The equations do not fix it. The packet and the state are made for one start and one end `T`, and no values are given for `K₀` and `E`. They depend on the history, on `T`, on the energies and on `f`. A place that stands still at the start is left out (`∑ k = 0`, which the rule allows only for `Λ = 0` and `k = 0`, flat space at rest). -/
namespace Ownages
open scoped InnerProductSpace
open Set Function Placegravity Strongweak Movingwave Gravitytime Historywave Anyhistory Anylapse Anyevolution Anygoes Localgravity Contained Anylaw Allrules

variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- A place without curvature, with a body whose levels are the constant numbers `l a`. -/
def still {T : Type*} (l : T → ℝ) : Site T := ⟨fun _ => 0, fun a _ => l a⟩

theorem still_smooth {T : Type*} (l : T → ℝ) : (still l).Smooth := ⟨fun _ => contDiff_const, fun _ _ => contDiff_const⟩

/-- The metric, or the momentum, that is `u x` at the place `x`. -/
def apart (u : X → Pair → ℝ) : X × Pair → ℝ := fun i => u i.1 i.2

omit [Fintype X] [DecidableEq X] in
theorem apart_in {u : X → Pair → ℝ} (h : ∀ x, Pos (sym (u x))) : apart u ∈ U X := h

omit [∀ x, DecidableEq (S x)] in
theorem rule_still [∀ x, DecidableEq (S x)] (Λ : ℝ) (l : ∀ x, S x → ℝ) (p q : X × Pair → ℝ) (x : X) : (alone Λ fun x => still (l x)).rule p q x = Evenspace.flatrule Λ (here p x) (here q x) := by
  rw [Evenspace.rule_split]
  simp only [alone, still, mul_zero, sub_zero]
  rfl

/-- The force at the place `x`, for any lapse, where the rule of every place is true. The slopes of the lapse give nothing there. -/
theorem force_apart (Λ : ℝ) (l : ∀ x, S x → ℝ) {N : X → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ 1 (N x) (U X)) {u : X → Pair → ℝ} (pos : ∀ x, Pos (sym (u x))) (v : X → Pair → ℝ) (rule : ∀ x, Evenspace.flatrule Λ (v x) (u x) = 0) (x : X) (P : Pair) :
    1 / 2 * hill (ham ((alone Λ fun x => still (l x)).law N fun _ _ => 0) (apart v)) (apart u) (x, P) = N x (apart u) * (√(sym (u x)).det)⁻¹ * hill (fun u => √(sym u).det * Evenspace.flatrule Λ (v x) u) (u x) P := by
  have hq : apart u ∈ U X := apart_in pos
  have mem : U X ∈ nhds (apart u) := U_open.mem_nhds hq
  have e : ham ((alone Λ fun x => still (l x)).law N fun _ _ => 0) (apart v) = fun q => 2 * ∑ y, N y q * Evenspace.flatrule Λ (v y) (here q y) := by
    funext q
    have := gravity_ham (alone Λ fun x => still (l x)) N (fun _ _ => 0) (apart v) q
    simp only [zero_mul, Finset.sum_const_zero, add_zero, rule_still] at this
    have a : ∀ y, here (apart v) y = v y := fun _ => rfl
    simp only [a] at this
    linarith
  have one : ∀ y, HasDerivAt (fun t : ℝ => N y (apart u + t • along (x, P)) * Evenspace.flatrule Λ (v y) (here (apart u + t • along (x, P)) y))
      (if y = x then N x (apart u) * (√(sym (u x)).det)⁻¹ * hill (fun u => √(sym u).det * Evenspace.flatrule Λ (v x) u) (u x) P else 0) 0 := fun y => by
    have dN := Evenspace.line (Evenspace.has_slope (sN y) hq) (along (x, P))
    have hd : 0 < (sym (u y)).det := det_pos hq y
    have s0 : √(sym (u y)).det ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have dF : DifferentiableAt ℝ (fun u => Evenspace.flatrule Λ (v y) u) (u y) :=
      ((Evenspace.flatrule_smooth (m := 1) Λ (v y)).contDiffAt (Evenspace.good_open.mem_nhds (pos y))).differentiableAt le_rfl
    have dS : DifferentiableAt ℝ (fun u : Pair → ℝ => √(sym u).det) (u y) :=
      ((Evenspace.scale_smooth (m := 1)).contDiffAt (Evenspace.good_open.mem_nhds (pos y))).differentiableAt le_rfl
    have h0 : ∀ t : ℝ, here (apart u + t • along (x, P)) y = if y = x then u y + t • along P else u y := fun t => by
      rw [here_along]
      by_cases h : x = y
      · rw [if_pos h, if_pos h.symm]; rfl
      · rw [if_neg h, if_neg (Ne.symm h), smul_zero, add_zero]; rfl
    by_cases h : y = x
    · subst h
      simp only [h0, if_true]
      have l1 := Evenspace.line dF (along P)
      have l2 := Evenspace.line dS (along P)
      have l3 := Evenspace.line (dS.mul dF) (along P)
      have k := l3.unique (l2.mul l1)
      refine (dN.mul l1).congr_deriv ?_
      have h1 : hill (fun u => √(sym u).det * Evenspace.flatrule Λ (v y) u) (u y) P = _ := k
      rw [h1]
      simp only [zero_smul, add_zero, rule, mul_zero, zero_add]
      field_simp
    · simp only [h0, if_neg h, rule, mul_zero]
      exact hasDerivAt_const _ _
  have tot := (HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ Finset.univ) => one y).const_mul 2
  have s : DifferentiableAt ℝ (fun q => 2 * ∑ y, N y q * Evenspace.flatrule Λ (v y) (here q y)) (apart u) := by
    refine DifferentiableAt.const_mul ?_ 2
    refine DifferentiableAt.fun_sum fun y _ => (Evenspace.has_slope (sN y) hq).mul ?_
    refine Evenspace.has_slope (X := X) ?_ hq
    exact (Evenspace.flatrule_smooth (m := 1) Λ (v y)).comp (contDiff_pi.mpr fun P => contDiff_apply ℝ ℝ (y, P)).contDiffOn fun q hq => hq y
  have := (Evenspace.line s (along (x, P))).unique tot
  rw [e]
  have h2 : hill (fun q => 2 * ∑ y, N y q * Evenspace.flatrule Λ (v y) (here q y)) (apart u) (x, P) = _ := this
  rw [h2, Finset.sum_ite_eq' Finset.univ]
  simp

theorem speed_apart (Λ : ℝ) (l : ∀ x, S x → ℝ) (N : X → (X × Pair → ℝ) → ℝ) (u v : X → Pair → ℝ) (x : X) (P : Pair) :
    speed ((alone Λ fun x => still (l x)).law N fun _ _ => 0) (apart v) (apart u) (x, P) = 2 * N x (apart u) * form (sym (u x)) (unit P) (mom (v x)) := by
  rw [alone_speed]
  simp only [dewitt_row]
  rw [Fintype.sum_eq_single x fun y hy => by rw [if_neg (Ne.symm hy), mul_zero], if_pos rfl]
  rfl

/-- **Histories of places that do not act on one another.** The metric at the place `x` has the lengths `exp (b x s a)` along the three axes. `N` is any lapse. With `r = N / √det` at each place, let `b' = r (k - (∑ k) / 2)` and `k' = - r 2Λ exp (2 ∑ b)`, and let the rule of every place be true. -/
structure Story (Λ : ℝ) (N : X → (X × Pair → ℝ) → ℝ) (T : ℝ) (b k : X → ℝ → Fin 3 → ℝ) : Prop where
  db : ∀ s ∈ Icc 0 T, ∀ x a, HasDerivAt (fun s => b x s a) (N x (apart fun x => drawn (size (b x s))) * Real.exp (-∑ c, b x s c) * (k x s a - (∑ c, k x s c) / 2)) s
  dk : ∀ s ∈ Icc 0 T, ∀ x a, HasDerivAt (fun s => k x s a) (-(N x (apart fun x => drawn (size (b x s))) * Real.exp (-∑ c, b x s c) * (2 * Λ * Real.exp (2 * ∑ c, b x s c)))) s
  rule : ∀ s ∈ Icc 0 T, ∀ x, ∑ a, k x s a ^ 2 - (∑ a, k x s a) ^ 2 / 2 + 2 * Λ * Real.exp (2 * ∑ a, b x s a) = 0

/-- The metric of such a history. -/
noncomputable def sizes (b : X → ℝ → Fin 3 → ℝ) (s : ℝ) : X × Pair → ℝ := apart fun x => drawn (size (b x s))
/-- The momentum of such a history. -/
noncomputable def pulls (b k : X → ℝ → Fin 3 → ℝ) (s : ℝ) : X × Pair → ℝ := apart fun x => drawn (pull (b x s) (k x s))

theorem drawn_mul (d : Fin 3 → ℝ) (r : ℝ) (P : Pair) : r * drawn d P = drawn (fun a => r * d a) P := by
  unfold drawn
  split_ifs <;> simp

/-- **They obey Hamilton's equations.** -/
theorem story_moves {Λ : ℝ} (l : ∀ x, S x → ℝ) {N : X → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ 1 (N x) (U X)) {T : ℝ} {b k : X → ℝ → Fin 3 → ℝ} (h : Story Λ N T b k) :
    Motion ((alone Λ fun x => still (l x)).law N fun _ _ => 0) T (sizes b) (pulls b k) := by
  refine ⟨fun s hs ⟨x, P⟩ => ?_, fun s hs ⟨x, P⟩ => ?_⟩
  · have e : speed ((alone Λ fun x => still (l x)).law N fun _ _ => 0) (pulls b k s) (sizes b s) (x, P) = drawn (fun a => 2 * (size (b x s) a * (N x (sizes b s) * Real.exp (-∑ c, b x s c) * (k x s a - (∑ c, k x s c) / 2)))) P := by
      rw [pulls, sizes, speed_apart]
      have f : form (sym (drawn (size (b x s)))) (unit P) (mom (drawn (pull (b x s) (k x s)))) = Real.exp (-∑ c, b x s c) * core (sym (drawn (size (b x s)))) (unit P) (mom (drawn (pull (b x s) (k x s)))) := by
        rw [form, volume, Real.exp_neg, core]
      rw [f, sym_drawn, mom_drawn, core_diag]
      simp only [pull_size]
      rw [unit_sum, ← mul_assoc, drawn_mul]
      congr 1
      funext a
      ring
    rw [e]
    exact drawn_moves (fun a => ((h.db s hs x a).const_mul 2).exp.congr_deriv (by rw [size, sizes]; ring)) P
  · have f := force_apart Λ l sN (u := fun x => drawn (size (b x s))) (fun x => drawn_pos (size_pos _)) (fun x => drawn (pull (b x s) (k x s))) (fun x => by rw [flat_value, h.rule s hs x, mul_zero]) x P
    rw [neg_mul]
    rw [show 1 / 2 * hill (ham ((alone Λ fun x => still (l x)).law N fun _ _ => 0) (pulls b k s)) (sizes b s) (x, P) = _ from f, volume, ← Real.exp_neg, rule_force _ _ _ (size_pos _), drawn_mul]
    have one : ∀ a, HasDerivAt (fun s => pull (b x s) (k x s) a) (-(N x (sizes b s) * Real.exp (-∑ c, b x s c) * (2 * pull (b x s) (k x s) a * (pull (b x s) (k x s) a * size (b x s) a) - (∑ c, pull (b x s) (k x s) c * size (b x s) c) * pull (b x s) (k x s) a + 2 * Λ * (size (b x s) 0 * size (b x s) 1 * size (b x s) 2 / size (b x s) a)))) s := fun a => by
      have v : size (b x s) 0 * size (b x s) 1 * size (b x s) 2 / size (b x s) a = Real.exp (2 * ∑ c, b x s c) * Real.exp (-(2 * b x s a)) := by
        rw [size, size, size, size, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_three]
        congr 1
        ring
      have d : HasDerivAt (fun s => Real.exp (-(2 * b x s a))) _ s := ((h.db s hs x a).const_mul 2).fun_neg.exp
      refine ((h.dk s hs x a).mul d).congr_deriv ?_
      rw [v]
      simp only [pull_size]
      simp only [Allrules.pull, sizes]
      ring
    refine (drawn_moves one P).congr_deriv ?_
    rw [← neg_one_mul (drawn _ P), drawn_mul]
    congr 1
    funext a
    rw [sizes]
    ring

/-! ### The wave that starts with the momentum of the history -/

section
variable {X : Type*} {S : X → Type*}

/-- The logarithm of the determinant along such a history. -/
theorem logs_sizes (b : X → ℝ → Fin 3 → ℝ) (s : ℝ) (x : X) : logs (sizes b s) (x, 2) = 2 * ∑ a, b x s a := by
  rw [logs_det]
  have : (met (sizes b s) x).det = Real.exp (2 * ∑ a, b x s a) := by
    show (sym (drawn (size (b x s)))).det = _
    rw [det_drawn, size, size, size, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_three]
    congr 1
    ring
  rw [this, Real.log_exp]

theorem drawn_pair (d : Fin 3 → ℝ) (a b : Fin 3) : drawn d (pair a b) = if a = b then d a else 0 := by
  have := congrFun (congrFun (sym_drawn d) a) b
  rwa [sym_apply, Matrix.diagonal_apply] at this

theorem drawn_entry (d : Fin 3 → ℝ) (a b : Fin 3) (h : a ≤ b) : drawn d ⟨(a, b), h⟩ = if a = b then d a else 0 := rfl

/-- At a metric with nothing beside the diagonal the slope of the logarithm of the minor `m` is `1 / g a` on the first `m + 1` axes. -/
theorem slope_drawn (g : Fin 3 → ℝ) (h : ∀ a, 0 < g a) (m : Fin 3) (P : Pair) : back (grad (drawn g) m) P / minor (drawn g) m = drawn (fun a => if a ≤ m then (g a)⁻¹ else 0) P := by
  have n := fun a => (h a).ne'
  have n0 := n 0
  have n1 := n 1
  have n2 := n 2
  obtain ⟨⟨a, b⟩, hP⟩ := P
  rw [drawn_entry]
  have d : (sym (drawn g)).det = g 0 * g 1 * g 2 := det_drawn _
  fin_cases m <;> fin_cases a <;> fin_cases b <;> first
    | exact absurd hP (by decide)
    | (simp [minor, grad, back, drawn_pair, d]; done)
    | (simp [minor, grad, back, drawn_pair, d]; field_simp)

theorem lean_drawn [DecidableEq X] (u : X → Fin 3 → ℝ) (h : ∀ x a, 0 < u x a) (y x : X) (m : Fin 3) (P : Pair) :
    lean (apart fun x => drawn (u x)) (y, m) (x, P) = if x = y then drawn (fun a => if a ≤ m then (u x a)⁻¹ else 0) P else 0 := by
  unfold lean
  by_cases e : x = y
  · subst e
    rw [if_pos rfl, if_pos rfl, ← slope_drawn _ (h x)]
    rfl
  · rw [if_neg e, if_neg e]

/-- The numbers of the wave that goes with the momenta `k` at the start, and a range for the logarithm of the determinant. -/
noncomputable def course (k : X → Fin 3 → ℝ) (r : X → ℝ) : Course X where
  σ x := (k x 0 - k x 1, k x 1 - k x 2)
  s x := if ∑ a, k x a < 0 then 1 else -1
  lo x := -(r x) - 1
  hi x := r x + 1

theorem square_course {T : Type*} (Λ : ℝ) (l : T → ℝ) (k : Fin 3 → ℝ) (t : ℝ) : square Λ (still l) (k 0 - k 1, k 1 - k 2) t = (6 * ∑ a, k a ^ 2 - 2 * (∑ a, k a) ^ 2) / 9 + 4 / 3 * Λ * Real.exp t := by
  simp only [square, still, Fin.sum_univ_three]
  ring

/-- If the rule is true the third number of the wave is the third momentum. -/
theorem third {T : Type*} {Λ : ℝ} (l : T → ℝ) {k : Fin 3 → ℝ} {t : ℝ} (rule : ∑ a, k a ^ 2 - (∑ a, k a) ^ 2 / 2 + 2 * Λ * Real.exp t = 0) :
    -((k 0 - k 1 + 2 * (k 1 - k 2)) / 3) - (if ∑ a, k a < 0 then 1 else -1) * √(square Λ (still l) (k 0 - k 1, k 1 - k 2) t) = k 2 := by
  have e : square Λ (still l) (k 0 - k 1, k 1 - k 2) t = ((∑ a, k a) / 3) ^ 2 := by
    rw [square_course]
    linear_combination (2 / 3) * rule
  rw [e, Real.sqrt_sq_eq_abs]
  have s : (if ∑ a, k a < 0 then (1 : ℝ) else -1) * |(∑ a, k a) / 3| = -((∑ a, k a) / 3) := by
    split_ifs with h
    · rw [abs_of_neg (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring
  rw [s, Fin.sum_univ_three]
  ring

/-- **Every history of this kind starts with the momentum of a wave.** -/
theorem start_fits [Fintype X] [DecidableEq X] {Λ : ℝ} (l : ∀ x, S x → ℝ) {b k : X → ℝ → Fin 3 → ℝ} (r : X → ℝ) (rule : ∀ x, ∑ a, k x 0 a ^ 2 - (∑ a, k x 0 a) ^ 2 / 2 + 2 * Λ * Real.exp (2 * ∑ a, b x 0 a) = 0) :
    pulls b k 0 = momentum Λ (fun x => still (l x)) (course (fun x => k x 0) r) (sizes b 0) := by
  funext ⟨x, P⟩
  have three := third (l x) (rule x)
  rw [momentum, Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => Finset.sum_eq_zero fun m _ => by rw [sizes, lean_drawn _ (fun x => size_pos _), if_neg (Ne.symm hy), mul_zero]]
  simp only [sizes, lean_drawn _ (fun x => size_pos _), if_true]
  have t2 : tilt Λ (fun x => still (l x)) (course (fun x => k x 0) r) (apart fun x => drawn (size (b x 0))) (x, 2) = k x 0 2 := by
    rw [← three]
    have := logs_sizes b 0 x
    rw [sizes] at this
    simp only [tilt, course, this]
    rfl
  have t0 : tilt Λ (fun x => still (l x)) (course (fun x => k x 0) r) (apart fun x => drawn (size (b x 0))) (x, 0) = k x 0 0 - k x 0 1 := rfl
  have t1 : tilt Λ (fun x => still (l x)) (course (fun x => k x 0) r) (apart fun x => drawn (size (b x 0))) (x, 1) = k x 0 1 - k x 0 2 := rfl
  rw [Fin.sum_univ_three, t0, t1, t2]
  show drawn (Allrules.pull (b x 0) (k x 0)) P = _
  rw [drawn_mul, drawn_mul, drawn_mul]
  obtain ⟨⟨a, c⟩, hP⟩ := P
  simp only [drawn_entry]
  by_cases h : a = c
  · simp only [if_pos h, Allrules.pull, size, Real.exp_neg]
    fin_cases a <;> simp <;> ring
  · simp only [if_neg h, add_zero]

theorem course_free {Λ : ℝ} (Λ0 : 0 ≤ Λ) (l : ∀ x, S x → ℝ) {k : X → Fin 3 → ℝ} {r : X → ℝ} (r0 : ∀ x, 0 ≤ r x) {t : X → ℝ} (rule : ∀ x, ∑ a, k x a ^ 2 - (∑ a, k x a) ^ 2 / 2 + 2 * Λ * Real.exp (t x) = 0) (live : ∀ x, ∑ a, k x a ≠ 0) :
    (course k r).Free Λ fun x => still (l x) where
  way x := by
    simp only [course]
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  less x := by
    have := r0 x
    simp only [course]
    linarith
  pos x u _ := by
    show 0 < square Λ (still (l x)) (k x 0 - k x 1, k x 1 - k x 2) u
    have s := sq_pos_of_ne_zero (live x)
    have nn : 0 ≤ (6 * ∑ a, k x a ^ 2 - 2 * (∑ a, k x a) ^ 2) / 9 := by
      have : (6 * ∑ a, k x a ^ 2 - 2 * (∑ a, k x a) ^ 2) / 9 = (k x 0 - k x 1) ^ 2 / 3 + (k x 0 + k x 1 - 2 * k x 2) ^ 2 / 9 := by
        simp only [Fin.sum_univ_three]
        ring
      rw [this]
      positivity
    rw [square_course]
    rcases Λ0.eq_or_lt with h | h
    · have := rule x
      rw [← h] at this ⊢
      nlinarith
    · have := mul_pos h (Real.exp_pos u)
      nlinarith

end

/-! ### The content, and the product form of the ages -/

/-- The energy of the body at the place `x`: its level `a` has the energy `l x a`. -/
noncomputable def rest (l : ∀ x, S x → ℝ) (x : X) : Content S →L[ℂ] Content S := levels fun b => l x (b x)

theorem rest_commute (l : ∀ x, S x → ℝ) (x y : X) : Commute (rest l x) (rest l y) := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun b => ?_
  show rest l x (rest l y v) b = rest l y (rest l x v) b
  simp only [rest, levels_at]
  ring

/-- The product over the places of `exp (- i τ x H x)`, for energies that commute. -/
noncomputable def grown {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (H : X → W →L[ℂ] W) (com : ∀ x y, Commute (H x) (H y)) (τ : X → ℝ) : W →L[ℂ] W :=
  Finset.univ.noncommProd (fun x => NormedSpace.exp ℂ (-(Complex.I * (τ x : ℂ)) • H x)) fun x _ y _ _ => (((com x y).smul_left _).smul_right _).exp ℂ

omit [DecidableEq X] in
theorem grown_sum {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (H : X → W →L[ℂ] W) (com : ∀ x y, Commute (H x) (H y)) (τ : X → ℝ) : grown H com τ = NormedSpace.exp ℂ (∑ x, (-(Complex.I * (τ x : ℂ))) • H x) :=
  (NormedSpace.exp_sum_of_commute (𝕂 := ℂ) Finset.univ (fun x => (-(Complex.I * (τ x : ℂ))) • H x) fun x _ y _ _ => ((com x y).smul_left _).smul_right _).symm

/-- **Each body gets older by its own age.** The product over the places of `exp (- i τ x H x)`, where `H x` is the energy of the body at `x`. -/
noncomputable def aged (l : ∀ x, S x → ℝ) (τ : X → ℝ) : Content S →L[ℂ] Content S := grown (rest l) (rest_commute l) τ

omit [∀ x, DecidableEq (S x)] in
/-- The exponential of a map that gives each amplitude its own factor. -/
theorem exp_at (A : Content S →L[ℂ] Content S) (b : ∀ x, S x) (a : ℂ) (h : ∀ v, A v b = a * v b) (v : Content S) : NormedSpace.exp ℂ A v b = Complex.exp a * v b := by
  have pw : ∀ n : ℕ, ∀ v, (A ^ n) v b = a ^ n * v b := fun n => by
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ', ContinuousLinearMap.mul_apply, h, ih, pow_succ']; ring
  have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  let e : (Content S →L[ℂ] Content S) →L[ℂ] ℂ := (EuclideanSpace.proj b : Content S →L[ℂ] ℂ).comp (ContinuousLinearMap.apply ℂ (Content S) v)
  have s1 := e.hasSum s
  have s2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right (v b)
  rw [← Complex.exp_eq_exp_ℂ] at s2
  refine s1.unique ?_
  convert s2 using 2 with n
  show ((n.factorial : ℂ)⁻¹ • (A ^ n)) v b = _
  rw [ContinuousLinearMap.smul_apply, PiLp.smul_apply, pw, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The amplitude of the levels `b` gets the phase `- ∑ τ x * l x (b x)`. So amplitudes that entangle the places are allowed. -/
theorem aged_at (l : ∀ x, S x → ℝ) (τ : X → ℝ) (v : Content S) (b : ∀ x, S x) : aged l τ v b = Complex.exp (-(Complex.I * ((∑ x, τ x * l x (b x) : ℝ) : ℂ))) * v b := by
  rw [aged, grown_sum]
  refine exp_at _ b _ (fun v => ?_) v
  rw [ContinuousLinearMap.sum_apply, eval_sum]
  simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, rest, levels_at, smul_eq_mul]
  rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

omit [∀ x, DecidableEq (S x)] in
/-- Every content that is not zero is the content of a wave at a given metric. -/
theorem carried_onto [∀ x, DecidableEq (S x)] {Λ : ℝ} {C : ∀ x, Site (S x)} {D : Course X} (h : D.Free Λ C) {q : X × Pair → ℝ} (hq : q ∈ D.range) (f : Content S) : ∃ α, carried Λ C D α q = f := by
  let w : (∀ x, S x) → ℂ := fun b => ∏ x, ((((√√(square Λ (C x) (D.σ x) (logs q (x, 2))))⁻¹ : ℝ) : ℂ) * Complex.exp (((-(D.s x * turned (square Λ (C x) (D.σ x)) (pace (C x) (b x)) (D.lo x) (logs q (x, 2))) : ℝ) : ℂ) * Complex.I))
  have w0 : ∀ b, w b ≠ 0 := fun b => Finset.prod_ne_zero_iff.mpr fun x _ => mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (h.pos x _ (hq.2 x)))).ne')) (Complex.exp_ne_zero _)
  refine ⟨fun b => f b / w b, PiLp.ext fun b => ?_⟩
  have e : carried Λ C D (fun b => f b / w b) q = ∑ b, (f b / w b * w b) • pure b := rfl
  rw [e, eval_sum, Finset.sum_eq_single b (fun b' _ n => ?_) fun n => absurd (Finset.mem_univ b) n]
  · simp [Localgravity.pure, div_mul_cancel₀ _ (w0 b)]
  · simp [Localgravity.pure, n.symm]

/-! ### The packet, and the theorem for every history of this kind -/

/-- **The explicit states tell time at every place.** The states that go in one direction at each place are quick waves in the sense of `Contained` and are bounded, and their equations are those of `Gravitytime`. So they tell time along every history that starts with the momentum of the wave and stays in the range. -/
theorem tells_time [Nonempty X] {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} (f : D.Free Λ C) (lev : ∀ x, Nonempty (S x)) (n : ℕ) {N : X → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X))
    {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → X × Pair → ℝ} (y : Motion ((alone Λ C).law N fun _ _ => 0) T q₀ p) (inside : tube T R q₀ ⊆ D.inner) (ball : Metric.closedBall (q₀ 0) |R| ⊆ D.inner) (start : p 0 = momentum Λ C D (q₀ 0))
    {M : ℝ → X × Pair → X × Pair → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes ((alone Λ C).law N fun _ _ => 0) T q₀ p M c A) (c0 : c 0 ≠ 0) (bend : ∀ i j, (M 0 i j).re = 2 * bowl (phase Λ C D) (q₀ 0) i j) {α : (∀ x, S x) → ℂ} {b : ∀ x, S x} (hα : α b ≠ 0) :
    ∃ K₀ E, 1 ≤ K₀ ∧ 0 ≤ E ∧ ∀ K, K₀ ≤ K → ∃ Ψ, (alone Λ C).Obeyed K Ψ ∧ Tells (n + 2) T R K E q₀ p M c A (fun s => ∑ x, N x (q₀ s) • levels fun b => (C x).level (b x) (logs (q₀ s) (x, 2))) (carried Λ C D α (q₀ 0)) Ψ := by
  have good := alone_good Λ o n
  have IU : D.inner ⊆ U X := fun _ hq => hq.1
  have h0 : q₀ 0 ∈ D.inner := ball (Metric.mem_closedBall_self (abs_nonneg R))
  have self : ∀ y, ∀ q ∈ U X, ∀ u v, ⟪((alone Λ C).laws y).energy q u, v⟫_ℂ = ⟪u, ((alone Λ C).laws y).energy q v⟫_ℂ := by
    rintro (x | y)
    · exact fun q hq => real_self (good.self x q hq) _
    · exact fun q hq => real_self (good.self' y q hq) _
  have sb : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (fun q => 2 * both N (fun _ _ => 0) y q) (U X) := by
    rintro (x | y)
    · exact contDiffOn_const.mul (sN x)
    · exact contDiffOn_const.mul contDiffOn_const
  obtain ⟨K₁, A₀, B, K1, A0, B0, fits⟩ := wave_fits o f
  obtain ⟨A₁, quick⟩ := quick_wave (inner_open D) ball (phase_smooth o f lev 3) (a := fun _ => 1) contDiffOn_const (carried_smooth o f α 1) (B * ∑ b, ‖α b‖)
  have ne := norm_pos_iff.mpr (carried_ne f hα (inner_range D h0))
  obtain ⟨K₂, E, K2, E0, main⟩ := contained_places (C := (alone Λ C).laws) (N := fun y q => 2 * both N (fun _ _ => 0) y q) U_open (laws_smooth good) self sb T0 R0 y (inside.trans IU) g c0 (A₀ * ∑ b, ‖α b‖) A₁ ne
  have e : (fun s => ∑ y, (2 * both N (fun _ _ => 0) y (q₀ s)) • ((alone Λ C).laws y).energy (q₀ s)) = fun s => ∑ x, N x (q₀ s) • levels fun b => (C x).level (b x) (logs (q₀ s) (x, 2)) := by
    funext s
    have two : ∀ (a : ℝ) (A : Content S →L[ℂ] Content S), (2 * a) • ((1 / 2 : ℝ) • A) = a • A := fun a A => by rw [smul_smul]; congr 1; ring
    rw [Fintype.sum_sum_type]
    simp only [both, Sum.elim_inr, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun x _ => two _ _
  rw [e] at main
  refine ⟨max K₁ K₂, E, K1.trans (le_max_left _ _), E0, fun K hK => ?_⟩
  have hK1 := (le_max_left _ _).trans hK
  have K1' := K1.trans hK1
  obtain ⟨u, u₁, u₂, -, h⟩ := fits K hK1
  obtain ⟨so, near⟩ := h α
  refine ⟨_, so, (main K ((le_max_right _ _).trans hK) _ ?_ (laws_obeyed good so (Historywave.tube y.cont) (inside.trans IU)) (fun q hq => (near q (inner_range D (inside hq))).2) (phase Λ C D (q₀ 0)) _ le_rfl ?_).1⟩
  · obtain ⟨Ψ₁, Ψ₂, s⟩ := so.energy (Classical.arbitrary X)
    exact s.cont
  · have := quick K K1' (single K D α u) fun x hx => by
      have i : q₀ 0 + x ∈ D.range := inner_range D (inside (in_tube ⟨le_rfl, T0⟩ (by rwa [add_sub_cancel_left])))
      have := (near _ i).1
      rw [one_mul, mul_comm Complex.I]
      refine this.trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) ?_
      exact (Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith) K1')).trans_eq (Real.sqrt_mul_self (by linarith))
    rw [phase_hill o f lev h0, ← start, one_smul] at this
    simpa only [bend] using this

/-- The width at the start: the bend of the phase as the real part, and one as the imaginary part. -/
noncomputable def wide₀ {ι : Type*} [DecidableEq ι] (B : ι → ι → ℝ) (i j : ι) : ℂ := ((2 * B i j : ℝ) : ℂ) + Complex.I * (if i = j then 1 else 0)

theorem packet_exists {Λ : ℝ} (l : ∀ x, S x → ℝ) {N : X → (X × Pair → ℝ) → ℝ} {n : ℕ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → X × Pair → ℝ}
    (y : Motion ((alone Λ fun x => still (l x)).law N fun _ _ => 0) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U X) (B : X × Pair → X × Pair → ℝ) (even : ∀ i j, B i j = B j i) :
    ∃ M c A, M 0 = wide₀ B ∧ c 0 = 1 ∧ Goes ((alone Λ fun x => still (l x)).law N fun _ _ => 0) T q₀ p M c A := by
  have good := alone_good Λ (fun x => still_smooth (l x)) n
  have self : ∀ y, ∀ q ∈ U X, ∀ u v, ⟪((alone Λ fun x => still (l x)).laws y).energy q u, v⟫_ℂ = ⟪u, ((alone Λ fun x => still (l x)).laws y).energy q v⟫_ℂ := by
    rintro (x | y)
    · exact fun q hq => real_self (good.self x q hq) _
    · exact fun q hq => real_self (good.self' y q hq) _
  have sb : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (fun q => 2 * both N (fun _ _ => 0) y q) (U X) := by
    rintro (x | y)
    · exact contDiffOn_const.mul (sN x)
    · exact contDiffOn_const.mul contDiffOn_const
  obtain ⟨M, c, A, M0, c0, -, -, g, -⟩ := Wholestory.places_time U_open (laws_smooth good) self sb T0 y inside (M₀ := wide₀ B) (fun i j => by simp only [wide₀, even i j, eq_comm (a := i)]) fun v v0 => by
    have im : ∀ i j, (wide₀ B i j).im = if i = j then 1 else 0 := fun i j => by
      unfold wide₀
      split_ifs <;> simp
    have e : ∑ i, ∑ j, v i * (wide₀ B i j).im * v j = ∑ i, v i ^ 2 := Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [im, if_neg (Ne.symm hj)]; ring) fun h => absurd (Finset.mem_univ i) h, im, if_pos rfl]
      ring
    rw [e]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp v0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by have : v i ≠ 0 := hi; positivity⟩
  exact ⟨M, c, A, M0, c0, g⟩

/-- **The body at each place gets older by its own age.** This says: there are a packet along the history `q₀`, `p`, a radius `R` and numbers `K₀` and `E`, such that for every `K ≥ K₀` there is a state `Ψ` that obeys the equation of every place, and for what it says about the bodies (`told`) the following is true.

1. At the start it is not zero, and its direction is the one of `f`, up to a phase and the error `E / √K`.
2. At each moment `t ∈ [0, T]` it is the product over the places of `exp (- i τ x t H x)` on what it is at the start (`aged`), up to `E / √K` times its size at the start. -/
def Ages (Λ : ℝ) (l : ∀ x, S x → ℝ) (N : X → (X × Pair → ℝ) → ℝ) (T : ℝ) (q₀ p : ℝ → X × Pair → ℝ) (f : Content S) (τ : X → ℝ → ℝ) : Prop :=
  ∃ R M c A K₀ E, 0 < R ∧ tube T R q₀ ⊆ U X ∧ Goes ((alone Λ fun x => still (l x)).law N fun _ _ => 0) T q₀ p M c A ∧ 1 ≤ K₀ ∧ 0 ≤ E ∧ ∀ K, K₀ ≤ K → ∃ Ψ, (alone Λ fun x => still (l x)).Obeyed K Ψ ∧
    told K R q₀ p M c A Ψ 0 ≠ 0 ∧
    (∃ u : ℂ, ‖u‖ = 1 ∧ ‖(‖told K R q₀ p M c A Ψ 0‖⁻¹ : ℂ) • told K R q₀ p M c A Ψ 0 - u • (‖f‖⁻¹ : ℂ) • f‖ ≤ E / √K) ∧
    ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - aged l (fun x => τ x t) (told K R q₀ p M c A Ψ 0)‖ ≤ E / √K * ‖told K R q₀ p M c A Ψ 0‖

/-- **Time at every place, for every history of this kind.** Let `b`, `k` be a history in the sense of `Story`, for any smooth lapse `N`, with `Λ ≥ 0`, and let no place stand still at the start (`∑ k ≠ 0`). Let `f` be any content that is not zero. Then there are states that obey the equation of every place and in which the body at each place gets older by the integral of the lapse there. -/
theorem story_age [Nonempty X] {Λ : ℝ} (Λ0 : 0 ≤ Λ) (l : ∀ x, S x → ℝ) {N : X → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ 3 (N x) (U X)) {T : ℝ} (T0 : 0 ≤ T) {b k : X → ℝ → Fin 3 → ℝ} (h : Story Λ N T b k) (live : ∀ x, ∑ a, k x 0 a ≠ 0) {f : Content S} (f0 : f ≠ 0) :
    Ages Λ l N T (sizes b) (pulls b k) f fun x t => ∫ s in (0 : ℝ)..t, N x (sizes b s) := by
  obtain ⟨β, hβ⟩ : ∃ β, f β ≠ 0 := by
    by_contra no
    push_neg at no
    exact f0 (PiLp.ext no)
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T0⟩
  have cb : ∀ x, ContinuousOn (fun s => 2 * ∑ a, b x s a) (Icc 0 T) := fun x => continuousOn_const.mul (continuousOn_finset_sum _ fun a _ s hs => (h.db s hs x a).continuousAt.continuousWithinAt)
  choose r hr using fun x => isCompact_Icc.exists_bound_of_continuousOn (cb x)
  have r0 : ∀ x, 0 ≤ r x := fun x => (norm_nonneg _).trans (hr x 0 z0)
  have rule0 := h.rule 0 z0
  let D := course (fun x => k x 0) r
  have free : D.Free Λ fun x => still (l x) := course_free Λ0 l r0 rule0 live
  have y := story_moves l (fun x => (sN x).of_le (by norm_num)) h
  have path : ∀ s ∈ Icc 0 T, sizes b s ∈ D.inner := fun s hs => ⟨apart_in fun x => drawn_pos (size_pos _), fun x => by
    rw [logs_sizes]
    have := abs_le.mp (hr x s hs)
    constructor
    · show -(r x) - 1 < _
      linarith [this.1]
    · show _ < r x + 1
      linarith [this.2]⟩
  obtain ⟨R₁, R₁0, h₁⟩ := room (inner_open D) y.cont path
  have h0 := path 0 z0
  obtain ⟨R₂, R₂0, h₂⟩ := Metric.isOpen_iff.mp (inner_open D) _ h0
  have smaller : ∀ {R : ℝ}, 0 < R → |R| = R := fun h => abs_of_pos h
  let R := min R₁ (R₂ / 2)
  have R0 : 0 < R := lt_min R₁0 (half_pos R₂0)
  have inside : tube T R (sizes b) ⊆ D.inner := h₁ R R0 (min_le_left _ _)
  have ball : Metric.closedBall (sizes b 0) |R| ⊆ D.inner := (Metric.closedBall_subset_ball (by rw [smaller R0]; exact (min_le_right _ _).trans_lt (half_lt_self R₂0))).trans h₂
  have start := start_fits l r rule0
  have sN' : ∀ x, ContDiffOn ℝ (0 + 3 : ℕ) (N x) (U X) := sN
  obtain ⟨M, c, A, M0, c0, g⟩ := packet_exists l sN' T0 y (fun s hs => (path s hs).1) (bowl (phase Λ (fun x => still (l x)) D) (sizes b 0)) (bowl_even _ _)
  obtain ⟨α, hα⟩ := carried_onto free (inner_range D h0) f
  obtain ⟨β', hβ'⟩ : ∃ β, α β ≠ 0 := by
    by_contra no
    push_neg at no
    refine f0 (hα.symm.trans ?_)
    simp [carried, no]
  obtain ⟨K₀, E, K1, E0, main⟩ := tells_time (fun x => still_smooth (l x)) free (fun x => ⟨β x⟩) 0 sN' T0 R0 y inside ball start g (by rw [c0]; exact one_ne_zero) (fun i j => by rw [M0]; unfold wide₀; split_ifs <;> simp) hβ'
  refine ⟨R, M, c, A, K₀, E, R0, fun q hq => (inside hq).1, g, K1, E0, fun K hK => ?_⟩
  obtain ⟨Ψ, so, tells⟩ := main K hK
  refine ⟨Ψ, so, tells.some, hα ▸ tells.content, fun t ht => ?_⟩
  obtain ⟨φ, φ0, cφ, dφ, e⟩ := older (rest_commute l) T0 (r := fun x s => N x (sizes b s)) (fun x => (sN x).continuousOn.comp y.cont fun s hs => (path s hs).1) (told K R (sizes b) (pulls b k) M c A Ψ 0)
  have near := (tells.follows φ ⟨cφ, dφ, φ0⟩ t ht).1
  rw [e t ht] at near
  exact near

/-! ### Examples in which nothing is given -/

/-- The ages in the statement can be replaced by their values. -/
theorem Ages.same {Λ : ℝ} {l : ∀ x, S x → ℝ} {N : X → (X × Pair → ℝ) → ℝ} {T : ℝ} {q₀ p : ℝ → X × Pair → ℝ} {f : Content S} {τ τ' : X → ℝ → ℝ} (h : Ages Λ l N T q₀ p f τ) (e : ∀ t ∈ Icc 0 T, ∀ x, τ x t = τ' x t) : Ages Λ l N T q₀ p f τ' := by
  obtain ⟨R, M, c, A, K₀, E, R0, i, g, K1, E0, main⟩ := h
  refine ⟨R, M, c, A, K₀, E, R0, i, g, K1, E0, fun K hK => ?_⟩
  obtain ⟨Ψ, so, some, start, near⟩ := main K hK
  refine ⟨Ψ, so, some, start, fun t ht => ?_⟩
  rw [show (fun x => τ' x t) = fun x => τ x t from funext fun x => (e t ht x).symm]
  exact near t ht

omit [Fintype X] [DecidableEq X] in
/-- The volume of a cell along a history. -/
theorem volume_sizes (b : X → ℝ → Fin 3 → ℝ) (s : ℝ) (x : X) : √(met (sizes b s) x).det = Real.exp (∑ a, b x s a) := volume (b x s)

omit [Fintype X] [DecidableEq X] in
/-- Kasner's space with its own exponents `p x`, its own start `e x` and its own pace `ν x` at each place, if the lapse is `ν x` times the volume of a cell. -/
theorem kasner_story {p : X → Fin 3 → ℝ} (rule : ∀ x, ∑ a, p x a ^ 2 = (∑ a, p x a) ^ 2) (e : X → Fin 3 → ℝ) (ν : X → ℝ) (T : ℝ) :
    Story 0 (fun x q => ν x * √(met q x).det) T (fun x s a => p x a * (ν x * s) + e x a) fun x _ a => p x a - ∑ c, p x c where
  db s _ x a := by
    have v := volume_sizes (fun x s a => p x a * (ν x * s) + e x a) s x
    rw [sizes] at v
    rw [v, mul_assoc (ν x), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    refine (((hasDerivAt_id s).const_mul (ν x)).const_mul (p x a)).add_const (e x a) |>.congr_deriv ?_
    simp only [Fin.sum_univ_three]
    ring
  dk s _ x a := (hasDerivAt_const s _).congr_deriv (by ring)
  rule s _ x := by
    have := rule x
    simp only [Fin.sum_univ_three] at this ⊢
    linear_combination this

/-- **States of gravity in which the body at each place gets older by its own age: no history, packet or state is given.** There are finitely many places. At each place there is Kasner's space with its own exponents `p x` (`∑ p² = (∑ p)²`, `∑ p ≠ 0`), its own start `e x` and its own pace `ν x`: the three lengths are `exp (p x a * ν x * s + e x a)`. The body at `x` has any finite set of levels with any energies `l x`. `f` is any content of all places together that is not zero; it may entangle the places. Then for every `T ≥ 0` there are states that obey the equation of every place and in which the body at `x` gets older by `∫ ν x exp (∑ p * ν x * s + ∑ e) ds`, which is the time that relativity gives to a body at rest there. A clock that goes forward has `ν x > 0`; the proof does not need it. -/
theorem places_age [Nonempty X] (l : ∀ x, S x → ℝ) {p : X → Fin 3 → ℝ} (rule : ∀ x, ∑ a, p x a ^ 2 = (∑ a, p x a) ^ 2) (live : ∀ x, ∑ a, p x a ≠ 0) (e : X → Fin 3 → ℝ) (ν : X → ℝ) {T : ℝ} (T0 : 0 ≤ T) {f : Content S} (f0 : f ≠ 0) :
    Ages 0 l (fun x q => ν x * √(met q x).det) T (sizes fun x s a => p x a * (ν x * s) + e x a) (pulls (fun x s a => p x a * (ν x * s) + e x a) fun x _ a => p x a - ∑ c, p x c) f
      fun x t => ∫ s in (0 : ℝ)..t, ν x * Real.exp (∑ a, (p x a * (ν x * s) + e x a)) := by
  have := story_age le_rfl l (fun x => contDiffOn_const.mul (root_smooth x)) T0 (kasner_story rule e ν T) (fun x => by
    have := live x
    simp only [Fin.sum_univ_three] at this ⊢
    intro no
    exact this (by linarith)) f0
  simpa only [volume_sizes] using this

/-- The ages in `places_age`, written out. -/
theorem kasner_age {P : ℝ} (P0 : P ≠ 0) (B ν t : ℝ) : ∫ s in (0 : ℝ)..t, ν * Real.exp (P * (ν * s) + B) = Real.exp B * ((Real.exp (P * (ν * t)) - 1) / P) := by
  have d : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (P * (ν * s) + B) / P) (ν * Real.exp (P * (ν * s) + B)) s := fun s _ =>
    ((((hasDerivAt_id s).const_mul ν).const_mul P).add_const B).exp.div_const P |>.congr_deriv (by simp only [id, mul_one]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, mul_zero, zero_add, Real.exp_add]
  ring

/-- **The ages of two places differ.** With the same exponents and the same start, the place with the larger pace gets older faster. -/
theorem ages_differ {P : ℝ} (P0 : P ≠ 0) (B : ℝ) {ν ν' t : ℝ} (t0 : 0 < t) (less : ν < ν') : ∫ s in (0 : ℝ)..t, ν * Real.exp (P * (ν * s) + B) < ∫ s in (0 : ℝ)..t, ν' * Real.exp (P * (ν' * s) + B) := by
  rw [kasner_age P0, kasner_age P0]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos B)
  have m : ν * t < ν' * t := mul_lt_mul_of_pos_right less t0
  rcases P0.lt_or_gt with h | h
  · exact div_lt_div_of_neg_of_lt h (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left m h)) 1)
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left m h)) 1) h

/-- The ratio of these ages is not the ratio of the paces: twice the pace gives `exp (P ν t) + 1` times the age. -/
theorem twice_pace {P : ℝ} (P0 : P ≠ 0) (B ν t : ℝ) : ∫ s in (0 : ℝ)..t, 2 * ν * Real.exp (P * (2 * ν * s) + B) = (Real.exp (P * (ν * t)) + 1) * ∫ s in (0 : ℝ)..t, ν * Real.exp (P * (ν * s) + B) := by
  rw [kasner_age P0, kasner_age P0, show P * (2 * ν * t) = P * (ν * t) + P * (ν * t) by ring, Real.exp_add]
  ring

omit [Fintype X] [DecidableEq X] in
/-- Kasner's space at each place, if the lapse is the constant number `ν x` at the place `x`. The lengths are `exp (e x a) * (o x + d x * ν x s) ^ (p x a)` with `∑ p = ∑ p² = 1`. `o x` is the distance to the singularity at the start. If `d x = 1` the space at `x` gets larger, and if `d x = -1` it gets smaller. -/
theorem even_story {p : X → Fin 3 → ℝ} (one : ∀ x, ∑ a, p x a = 1) (two : ∀ x, ∑ a, p x a ^ 2 = 1) (e : X → Fin 3 → ℝ) {o d ν : X → ℝ} {T : ℝ} (early : ∀ x, 0 < o x) (late : ∀ x, 0 < o x + d x * ν x * T) :
    Story 0 (fun x _ => ν x) T (fun x s a => p x a * Real.log (o x + d x * (ν x * s)) + e x a) fun x _ a => d x * Real.exp (∑ c, e x c) * (p x a - 1) where
  db s hs x a := by
    have pos : 0 < o x + d x * (ν x * s) := by
      rcases le_total 0 (d x * ν x) with h | h
      · have := mul_nonneg h hs.1
        linarith [early x, mul_assoc (d x) (ν x) s]
      · have := mul_le_mul_of_nonpos_left hs.2 h
        linarith [late x, mul_assoc (d x) (ν x) s]
    have v : Real.exp (-∑ c, (p x c * Real.log (o x + d x * (ν x * s)) + e x c)) = (o x + d x * (ν x * s))⁻¹ * (Real.exp (∑ c, e x c))⁻¹ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, one x, one_mul, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log pos, Real.exp_neg]
    have l : HasDerivAt (fun s => o x + d x * (ν x * s)) (d x * ν x) s := by simpa using (((hasDerivAt_id s).const_mul (ν x)).const_mul (d x)).const_add (o x)
    refine (((l.log pos.ne').const_mul (p x a)).add_const (e x a)).congr_deriv ?_
    have o1 := one x
    rw [v, ← Finset.mul_sum, Finset.sum_sub_distrib, o1]
    have n := (Real.exp_pos (∑ c, e x c)).ne'
    have n' := pos.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  dk s _ x a := (hasDerivAt_const s _).congr_deriv (by ring)
  rule s _ x := by
    have o1 := one x
    have o2 := two x
    simp only [Fin.sum_univ_three] at o1 o2 ⊢
    generalize Real.exp (e x 0 + e x 1 + e x 2) = E
    have o3 : p x 2 = 1 - p x 0 - p x 1 := by linarith
    rw [o3] at o2 ⊢
    linear_combination d x ^ 2 * E ^ 2 * o2

/-- **The age at each place is a number of its own times the same parameter.** As `places_age`, but the lapse at the place `x` is the constant number `ν x`. The three lengths at `x` are `exp (e x a) * (o x + d x * ν x s) ^ (p x a)` with Kasner's exponents, `∑ p = ∑ p² = 1`. With `d x = 1` the space at `x` gets larger, and with `d x = -1` it gets smaller towards its singularity (the numbers `1` and `-1` are the usual ones, each number that is not zero is allowed). The history has to stop before a singularity (`late`). The body at `x` gets older by `ν x * t`. So the ratio of the ages of two places is the ratio of their `ν`. -/
theorem paces_age [Nonempty X] (l : ∀ x, S x → ℝ) {p : X → Fin 3 → ℝ} (one : ∀ x, ∑ a, p x a = 1) (two : ∀ x, ∑ a, p x a ^ 2 = 1) (e : X → Fin 3 → ℝ) {o d ν : X → ℝ} {T : ℝ} (T0 : 0 ≤ T) (early : ∀ x, 0 < o x) (late : ∀ x, 0 < o x + d x * ν x * T) (d0 : ∀ x, d x ≠ 0) {f : Content S} (f0 : f ≠ 0) :
    Ages 0 l (fun x _ => ν x) T (sizes fun x s a => p x a * Real.log (o x + d x * (ν x * s)) + e x a) (pulls (fun x s a => p x a * Real.log (o x + d x * (ν x * s)) + e x a) fun x _ a => d x * Real.exp (∑ c, e x c) * (p x a - 1)) f fun x t => ν x * t := by
  refine (story_age le_rfl l (fun x => contDiffOn_const) T0 (even_story one two e early late) (fun x => ?_) f0).same fun t _ x => ?_
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, one x]
    have n := (Real.exp_pos (∑ c, e x c)).ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact mul_ne_zero (mul_ne_zero (d0 x) n) (by norm_num)
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

omit [Fintype X] [DecidableEq X] in
/-- Space that grows or contracts at the constant rate `H` because of the cosmological constant `3 H²`, with its own pace `ν x` and its own start `e x` at each place. -/
theorem growing_story (H : ℝ) (e : X → Fin 3 → ℝ) (ν : X → ℝ) (T : ℝ) :
    Story (3 * H ^ 2) (fun x _ => ν x) T (fun x s a => H * (ν x * s) + e x a) fun x s _ => -(2 * H * Real.exp (∑ c, (H * (ν x * s) + e x c))) where
  db s _ x a := by
    refine (((hasDerivAt_id s).const_mul (ν x)).const_mul H).add_const (e x a) |>.congr_deriv ?_
    have n := (Real.exp_pos (∑ c, (H * (ν x * s) + e x c))).ne'
    rw [Real.exp_neg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  dk s _ x a := by
    have d : HasDerivAt (fun s => ∑ c, (H * (ν x * s) + e x c)) (3 * (H * ν x)) s := by
      have := HasDerivAt.fun_sum (u := Finset.univ) fun c (_ : c ∈ (Finset.univ : Finset (Fin 3))) => (((hasDerivAt_id s).const_mul (ν x)).const_mul H).add_const (e x c)
      refine this.congr_deriv ?_
      simp
    refine ((d.exp.const_mul (2 * H)).fun_neg).congr_deriv ?_
    have n := (Real.exp_pos (∑ c, (H * (ν x * s) + e x c))).ne'
    rw [Real.exp_neg, two_mul (∑ c, (H * (ν x * s) + e x c)), Real.exp_add]
    field_simp
  rule s _ x := by
    rw [two_mul (∑ c, (H * (ν x * s) + e x c)), Real.exp_add]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-- **The same with a cosmological constant.** Space at each place grows at the constant rate `H` (or contracts, if `H < 0`). The lapse at `x` is the constant number `ν x`, and the body at `x` gets older by `ν x * t`. -/
theorem growing_age [Nonempty X] (l : ∀ x, S x → ℝ) {H : ℝ} (H0 : H ≠ 0) (e : X → Fin 3 → ℝ) (ν : X → ℝ) {T : ℝ} (T0 : 0 ≤ T) {f : Content S} (f0 : f ≠ 0) :
    Ages (3 * H ^ 2) l (fun x _ => ν x) T (sizes fun x s a => H * (ν x * s) + e x a) (pulls (fun x s a => H * (ν x * s) + e x a) fun x s _ => -(2 * H * Real.exp (∑ c, (H * (ν x * s) + e x c)))) f fun x t => ν x * t := by
  refine (story_age (by positivity) l (fun x => contDiffOn_const) T0 (growing_story H e ν T) (fun x => ?_) f0).same fun t _ x => ?_
  · rw [Finset.sum_const]
    simp [H0, (Real.exp_pos _).ne']
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- The ratio of the ages of two places with constant lapses is the ratio of the lapses. -/
theorem ages_ratio (ν ν' : ℝ) {t : ℝ} (t0 : t ≠ 0) : ν * t / (ν' * t) = ν / ν' := mul_div_mul_right ν ν' t0

#print axioms still_smooth
#print axioms apart_in
#print axioms rule_still
#print axioms force_apart
#print axioms speed_apart
#print axioms drawn_mul
#print axioms story_moves
#print axioms logs_sizes
#print axioms drawn_pair
#print axioms drawn_entry
#print axioms slope_drawn
#print axioms lean_drawn
#print axioms square_course
#print axioms third
#print axioms start_fits
#print axioms course_free
#print axioms rest_commute
#print axioms grown_sum
#print axioms exp_at
#print axioms aged_at
#print axioms carried_onto
#print axioms tells_time
#print axioms packet_exists
#print axioms story_age
#print axioms Ages.same
#print axioms volume_sizes
#print axioms kasner_story
#print axioms places_age
#print axioms kasner_age
#print axioms ages_differ
#print axioms twice_pace
#print axioms even_story
#print axioms paces_age
#print axioms growing_story
#print axioms growing_age
#print axioms ages_ratio
end Ownages
