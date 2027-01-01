import Anyrest
import Solve

/- **A law with an additional energy that has no bound.** A law `U` is given, and a number that can be read off the states, like the number of all quanta. An additional energy changes this number by at most one, and its strength grows at most like the root of the number (`Steps`). Such an energy is not a bounded operator. Here the solutions of Schrödinger's equation are built for all states in which the number has a bound. The energy acts once, twice, and so on, and the sum of all these parts converges at all times (`bound_adds`), because the root of a number grows more slowly than the number. The sum obeys the equation (`sol_cut`), and it keeps its inner product with every other path that obeys the equation (`sol_keeps`). `Openpaths` makes a law of this. -/
namespace Openlaw
open scoped InnerProductSpace Topology
open ContinuousLinearMap MeasureTheory Filter Anyrest

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The quantity `H`, seen from the law `U` at the time `t`, with the factor of Schrödinger's equation. -/
noncomputable def seen (U : ℝ → V ≃ₗᵢ[ℂ] V) (H : V →L[ℂ] V) (t : ℝ) : V →L[ℂ] V := -Complex.I • (((U t).symm.toContinuousLinearEquiv : V →L[ℂ] V) * H * ((U t).toContinuousLinearEquiv : V →L[ℂ] V))

theorem seen_at (U : ℝ → V ≃ₗᵢ[ℂ] V) (H : V →L[ℂ] V) (t : ℝ) (v : V) : seen U H t v = -Complex.I • (U t).symm (H (U t v)) := rfl

theorem seen_norm (U : ℝ → V ≃ₗᵢ[ℂ] V) (H : V →L[ℂ] V) (t : ℝ) : ‖seen U H t‖ ≤ ‖H‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    rw [seen_at, norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map (U t) v]
    exact H.le_opNorm _

variable [CompleteSpace V]

/-- **Steps that change a number by at most one.** `U` is a law. `P L` keeps the part of a state in which a certain number is at most `L`. `D L` is the additional energy on this part. It changes the number by at most one, and its strength grows at most like the root of the number. So all `D L` together are one additional energy that need not have a bound. -/
structure Steps (U : ℝ → V ≃ₗᵢ[ℂ] V) (P D : ℕ → V →L[ℂ] V) (g : ℝ) : Prop where
  law : Goes U
  self : ∀ L, adjoint (P L) = P L
  nest : ∀ L M v, P L (P M v) = P (min L M) v
  short : ∀ L v, ‖P L v‖ ≤ ‖v‖
  full : ∀ v, Tendsto (fun L => P L v) atTop (𝓝 v)
  calm : ∀ L t v, P L (U t v) = U t (P L v)
  less : ∀ L v, D (L + 1) (P L v) = D L v
  up : ∀ L v, P (L + 1) (D L v) = D L v
  sym : ∀ L v, adjoint (D (L + 1)) (P L v) = D L v
  size : ∀ L : ℕ, ‖D L‖ ≤ g * √(L + 1)

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {P D : ℕ → V →L[ℂ] V} {g : ℝ}

theorem seen_cont (law : Goes U) (H : V →L[ℂ] V) (v : V) : Continuous fun t => (seen U H t).restrictScalars ℝ v :=
  (Lawstands.seen_cont (K := fun _ => H) law.cont (fun _ => continuous_const) v).const_smul (-Complex.I)

theorem seen_along (law : Goes U) (H : V →L[ℂ] V) {y : ℝ → V} (hy : Continuous y) : Continuous fun t => seen U H t (y t) :=
  Solve.along (A := fun t => (seen U H t).restrictScalars ℝ) (seen_cont law H) hy

theorem g_nonneg (h : Steps U P D g) : 0 ≤ g := by
  have := (norm_nonneg _).trans (h.size 0)
  simpa using this

theorem keep (h : Steps U P D g) {L M : ℕ} (le : L ≤ M) {v : V} (hv : P L v = v) : P M v = v := by
  rw [← hv, h.nest, min_eq_right le]

/-- A larger cut of the energy does the same on a smaller part. -/
theorem less' (h : Steps U P D g) {L M : ℕ} (le : L ≤ M) (v : V) : D M (P L v) = D L v := by
  induction M, le using Nat.le_induction with
  | base =>
    have e : P L (P L v) = P L v := by rw [h.nest, min_self]
    rw [← h.less L (P L v), e, h.less]
  | succ M le ih => rw [← keep h le (v := P L v) (by rw [h.nest, min_self]), h.less, ih]

theorem up' (h : Steps U P D g) {L M : ℕ} (le : L + 1 ≤ M) (v : V) : P M (D L v) = D L v := keep h le (h.up L v)

theorem sym' (h : Steps U P D g) {L M : ℕ} (le : L + 1 ≤ M) (v : V) : adjoint (D M) (P L v) = D L v := by
  obtain ⟨M, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  rw [← keep h (L := L) (M := M) (by omega) (v := P L v) (by rw [h.nest, min_self]), h.sym, less' h (by omega)]

/-- The energy, cut behind itself. -/
theorem cut (h : Steps U P D g) {L M : ℕ} (le : L + 1 ≤ M) (v : V) : P L (D M v) = adjoint (D L) v := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← adjoint_inner_left, h.self, ← adjoint_inner_left, sym' h le, adjoint_inner_right]

theorem calm' (h : Steps U P D g) (L : ℕ) (t : ℝ) (v : V) : P L ((U t).symm v) = (U t).symm (P L v) := by
  apply (U t).injective
  rw [← h.calm, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The energy between the parts, seen from the law, as a changing law on real scalars. -/
noncomputable abbrev run (U : ℝ → V ≃ₗᵢ[ℂ] V) (H : V →L[ℂ] V) (t : ℝ) : V →L[ℝ] V := (seen U H t).restrictScalars ℝ

/-- What is left of `x` after the additional energy has acted `n` times. At the beginning the number is at most `m`. -/
noncomputable def part (U : ℝ → V ≃ₗᵢ[ℂ] V) (D : ℕ → V →L[ℂ] V) (m : ℕ) (x : V) (n : ℕ) : ℝ → V := Solve.term (run U (D (m + n))) x n

theorem run_less (h : Steps U P D g) {L M : ℕ} (le : L ≤ M) {w : V} (hw : P L w = w) (t : ℝ) : run U (D M) t w = run U (D L) t w := by
  show -Complex.I • (U t).symm (D M (U t w)) = -Complex.I • (U t).symm (D L (U t w))
  rw [← less' h le, h.calm, hw]

theorem run_up (h : Steps U P D g) {L M : ℕ} (le : L + 1 ≤ M) (w : V) (t : ℝ) : P M (run U (D L) t w) = run U (D L) t w := by
  show P M (-Complex.I • (U t).symm (D L (U t w))) = -Complex.I • (U t).symm (D L (U t w))
  rw [map_smul, calm' h, up' h le]

theorem run_cut (h : Steps U P D g) {L M : ℕ} (le : L + 1 ≤ M) (w : V) (t : ℝ) : P L (run U (D M) t w) = run U (adjoint (D L)) t w := by
  show P L (-Complex.I • (U t).symm (D M (U t w))) = -Complex.I • (U t).symm (adjoint (D L) (U t w))
  rw [map_smul, calm' h, cut h le]

theorem run_sym (H : V →L[ℂ] V) (t : ℝ) (v w : V) : ⟪v, run U (adjoint H) t w⟫_ℂ = -⟪run U H t v, w⟫_ℂ := by
  show ⟪v, -Complex.I • (U t).symm (adjoint H (U t w))⟫_ℂ = -⟪-Complex.I • (U t).symm (H (U t v)), w⟫_ℂ
  rw [inner_smul_left, inner_smul_right, ← LinearIsometryEquiv.inner_map_map (U t), ← LinearIsometryEquiv.inner_map_map (U t) _ w, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, adjoint_inner_right, map_neg, Complex.conj_I]
  ring

theorem run_norm (h : Steps U P D g) (L : ℕ) (t : ℝ) : ‖run U (D L) t‖ ≤ g * √(L + 1) := by
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact (seen_norm _ _ _).trans (h.size L)

theorem part_cont (h : Steps U P D g) (m : ℕ) (x : V) (n : ℕ) : Continuous (part U D m x n) := Solve.term_cont (seen_cont h.law _) x n

/-- The parts do not depend on the cut, and the number has grown by at most `n`. -/
theorem part_any (h : Steps U P D g) {m : ℕ} {x : V} (hx : P m x = x) (n : ℕ) : (∀ L, m + n ≤ L → ∀ t, Solve.term (run U (D L)) x n t = part U D m x n t) ∧ ∀ t, P (m + n) (part U D m x n t) = part U D m x n t := by
  induction n with
  | zero => exact ⟨fun L _ t => rfl, fun t => hx⟩
  | succ n ih =>
    obtain ⟨same, inside⟩ := ih
    have e : ∀ L, m + n ≤ L → ∀ t, Solve.term (run U (D L)) x (n + 1) t = ∫ s in (0 : ℝ)..t, run U (D (m + n)) s (part U D m x n s) := fun L le t => by
      show ∫ s in (0 : ℝ)..t, run U (D L) s (Solve.term (run U (D L)) x n s) = _
      refine intervalIntegral.integral_congr fun s _ => ?_
      show run U (D L) s (Solve.term (run U (D L)) x n s) = _
      rw [same L le, run_less h le (inside s)]
    refine ⟨fun L le t => (e L (by omega) t).trans (e (m + (n + 1)) (by omega) t).symm, fun t => ?_⟩
    have e' : part U D m x (n + 1) t = _ := e (m + (n + 1)) (by omega) t
    rw [e']
    have i : IntervalIntegrable (fun s => run U (D (m + n)) s (part U D m x n s)) volume 0 t := (Solve.along (seen_cont h.law _) (part_cont h m x n)).intervalIntegrable _ _
    rw [← (P (m + (n + 1))).intervalIntegral_comp_comm i]
    exact intervalIntegral.integral_congr fun s _ => run_up h (by omega) _ _

omit [CompleteSpace V] in
theorem part_zero {m : ℕ} {x : V} (t : ℝ) : part U D m x 0 t = x := rfl

theorem part_moves (h : Steps U P D g) {m : ℕ} {x : V} (hx : P m x = x) (n : ℕ) (t : ℝ) : HasDerivAt (part U D m x (n + 1)) (run U (D (m + n)) t (part U D m x n t)) t := by
  have d := Solve.term_deriv (A := run U (D (m + (n + 1)))) (seen_cont h.law _) x n t
  rw [(part_any h hx n).1 _ (by omega), run_less h (by omega) ((part_any h hx n).2 t)] at d
  exact d

/-- The bound for the size of the part `n` up to the time `τ`. -/
noncomputable def bound (g : ℝ) (m : ℕ) (τ : ℝ) (n : ℕ) : ℝ := (g * √((m + n : ℕ) + 1) * τ) ^ n / n.factorial

theorem part_le (h : Steps U P D g) (m : ℕ) (x : V) (n : ℕ) {t τ : ℝ} (ht : |t| ≤ τ) : ‖part U D m x n t‖ ≤ bound g m τ n * ‖x‖ :=
  Solve.term_le (seen_cont h.law _) x (by have := g_nonneg h; positivity) (fun t _ => run_norm h (m + n) t) n t ht

theorem bound_nonneg (g0 : 0 ≤ g) (m : ℕ) {τ : ℝ} (τ0 : 0 ≤ τ) (n : ℕ) : 0 ≤ bound g m τ n := by unfold bound; positivity

/-- All parts together have a finite size. The reason is that the root of the number grows more slowly than the number. -/
theorem bound_adds (g0 : 0 ≤ g) (m : ℕ) {τ : ℝ} (τ0 : 0 ≤ τ) : Summable (bound g m τ) := by
  have e4 : Real.exp 1 / 4 < 1 := by
    have a := Real.add_one_lt_exp (x := -(1 / 2 : ℝ)) (by norm_num)
    have b : Real.exp 1 * (Real.exp (-(1 / 2)) * Real.exp (-(1 / 2))) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have c : (1 : ℝ) / 4 < Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by nlinarith
    have d := mul_lt_mul_of_pos_left c (Real.exp_pos 1)
    rw [b] at d
    linarith
  have a := (summable_geometric_of_lt_one (by positivity) e4).mul_left (Real.exp (m + 1))
  have b := Real.summable_pow_div_factorial (4 * (g * τ) ^ 2)
  refine (a.add b).of_nonneg_of_le (bound_nonneg g0 m τ0) fun n => ?_
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set r := √((m + n : ℕ) + 1 : ℝ) with hr
  have r2 : r ^ 2 = m + n + 1 := by rw [hr, Real.sq_sqrt (by positivity)]; push_cast; ring
  have k : (r ^ 2) ^ n / n.factorial ≤ Real.exp (m + 1) * Real.exp 1 ^ n := by
    have := Real.pow_div_factorial_le_exp (r ^ 2) (sq_nonneg _) n
    refine this.trans (le_of_eq ?_)
    rw [r2, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have p : bound g m τ n = (r * (1 / 2)) ^ n * (2 * (g * τ)) ^ n / n.factorial := by
    rw [bound, ← mul_pow]
    congr 2
    ring
  have q : (r * (1 / 2)) ^ n * (2 * (g * τ)) ^ n ≤ ((r * (1 / 2)) ^ n) ^ 2 + ((2 * (g * τ)) ^ n) ^ 2 := by nlinarith [sq_nonneg ((r * (1 / 2)) ^ n - (2 * (g * τ)) ^ n), sq_nonneg ((r * (1 / 2)) ^ n), sq_nonneg ((2 * (g * τ)) ^ n)]
  have u : ((r * (1 / 2)) ^ n) ^ 2 / n.factorial ≤ Real.exp (m + 1) * (Real.exp 1 / 4) ^ n := by
    have e : ((r * (1 / 2)) ^ n) ^ 2 / n.factorial = (r ^ 2) ^ n / n.factorial * (1 / 4) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, mul_pow, mul_pow]
      norm_num
      ring
    rw [e, div_eq_mul_one_div (Real.exp 1) 4, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right k (by positivity)
  have v : ((2 * (g * τ)) ^ n) ^ 2 / n.factorial = (4 * (g * τ) ^ 2) ^ n / n.factorial := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    congr 2
    ring
  rw [p, ← v]
  refine (div_le_div_of_nonneg_right q f0.le).trans ?_
  rw [add_div]
  linarith

/-- One more step of the energy does not change this. -/
theorem bound_more (g0 : 0 ≤ g) (m : ℕ) {τ : ℝ} (τ0 : 0 ≤ τ) : Tendsto (fun n => g * √((m + n : ℕ) + 1) * bound g m τ n) atTop (𝓝 0) := by
  have a := ((bound_adds g0 m (mul_nonneg zero_le_two τ0)).tendsto_atTop_zero).const_mul (g * (m + 1))
  rw [mul_zero] at a
  refine squeeze_zero (fun n => mul_nonneg (by positivity) (bound_nonneg g0 m τ0 n)) (fun n => ?_) a
  have e : bound g m (2 * τ) n = 2 ^ n * bound g m τ n := by
    rw [bound, bound, ← mul_div_assoc, ← mul_pow]
    congr 2
    ring
  have b : √((m + n : ℕ) + 1 : ℝ) ≤ (m + 1) * 2 ^ n := by
    have n2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self
    have s : √((m + n : ℕ) + 1 : ℝ) ≤ (m + n : ℕ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (0 : ℝ) ≤ (m + n : ℕ) := Nat.cast_nonneg _
      nlinarith
    refine s.trans ?_
    push_cast
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  rw [e]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b g0) (bound_nonneg g0 m τ0 n)
  refine this.trans (le_of_eq ?_)
  ring

/-- The sum of all parts. -/
noncomputable def sol (U : ℝ → V ≃ₗᵢ[ℂ] V) (D : ℕ → V →L[ℂ] V) (m : ℕ) (x : V) (t : ℝ) : V := ∑' n, part U D m x n t

theorem sol_sum (h : Steps U P D g) (m : ℕ) (x : V) (t : ℝ) : HasSum (fun n => part U D m x n t) (sol U D m x t) :=
  (Summable.of_norm_bounded ((bound_adds (g_nonneg h) m (abs_nonneg t)).mul_right ‖x‖) fun n => part_le h m x n le_rfl).hasSum

theorem sol_cont (h : Steps U P D g) (m : ℕ) (x : V) : Continuous (sol U D m x) := by
  rw [continuous_iff_continuousAt]
  intro t
  have : ContinuousOn (sol U D m x) {s | |s| ≤ |t| + 1} := continuousOn_tsum (fun n => (part_cont h m x n).continuousOn) ((bound_adds (g_nonneg h) m (by positivity)).mul_right ‖x‖) fun n s hs => part_le h m x n hs
  exact this.continuousAt ((continuous_abs.tendsto t).eventually (Iic_mem_nhds (by linarith)))

theorem within {t s : ℝ} (hs : s ∈ Set.uIoc 0 t) : |s| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [Set.uIoc_of_le h] at hs; rw [abs_of_pos hs.1, abs_of_nonneg h]; exact hs.2
  · rw [Set.uIoc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]

/-- **Schrödinger's equation, cut at a number** `L`, for a path `z` that is seen from the law `U`. The equation holds for every cut. -/
def Cut (U : ℝ → V ≃ₗᵢ[ℂ] V) (P D : ℕ → V →L[ℂ] V) (z : ℝ → V) : Prop := ∀ (L : ℕ) (t : ℝ), P L (z t) = P L (z 0) + ∫ s in (0 : ℝ)..t, run U (adjoint (D L)) s (z s)

omit [CompleteSpace V] in
theorem sol_start {m : ℕ} {x : V} : sol U D m x 0 = x := by
  have : ∀ n ≠ 0, part U D m x n 0 = 0 := fun n hn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact intervalIntegral.integral_same
  rw [sol, tsum_eq_single 0 this]
  rfl

theorem sol_cut (h : Steps U P D g) {m : ℕ} {x : V} (hx : P m x = x) : Cut U P D (sol U D m x) := fun L t => by
  rw [sol_start]
  have g0 := g_nonneg h
  set A := run U (adjoint (D L)) with hA
  have nA : ∀ s, ‖A s‖ ≤ ‖adjoint (D L)‖ := fun s => by rw [hA, ContinuousLinearMap.norm_restrictScalars]; exact seen_norm _ _ _
  have k := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := t) (F := fun n s => A s (part U D m x n s)) (f := fun s => A s (sol U D m x s)) (fun n _ => ‖adjoint (D L)‖ * (bound g m |t| n * ‖x‖))
    (fun n => (Solve.along (seen_cont h.law _) (part_cont h m x n)).aestronglyMeasurable) (fun n => Eventually.of_forall fun s hs => ((A s).le_of_opNorm_le (nA s) _).trans (mul_le_mul_of_nonneg_left (part_le h m x n (within hs)) (norm_nonneg _)))
    (Eventually.of_forall fun s _ => ((bound_adds g0 m (abs_nonneg t)).mul_right _).mul_left _) intervalIntegrable_const (Eventually.of_forall fun s _ => (A s).hasSum (sol_sum h m x s))
  have e : ∀ n, P L (part U D m x (n + 1) t) = ∫ s in (0 : ℝ)..t, A s (part U D m x n s) := fun n => by
    set M := max (m + n + 1) (L + 1) with hM
    have i : ∀ s, part U D m x (n + 1) s = ∫ r in (0 : ℝ)..s, run U (D M) r (part U D m x n r) := fun s => by
      rw [← (part_any h hx (n + 1)).1 M (by omega)]
      show ∫ r in (0 : ℝ)..s, run U (D M) r (Solve.term (run U (D M)) x n r) = _
      simp only [(part_any h hx n).1 M (by omega)]
    rw [i, ← (P L).intervalIntegral_comp_comm ((Solve.along (seen_cont h.law _) (part_cont h m x n)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _ => run_cut h (by omega) _ _
  have q := ((P L).hasSum (sol_sum h m x t))
  rw [← hasSum_nat_add_iff' 1] at q
  simp only [Finset.range_one, Finset.sum_singleton, e] at q
  rw [← q.unique k, part_zero, add_sub_cancel]

/-- The first parts together. -/
noncomputable def head (U : ℝ → V ≃ₗᵢ[ℂ] V) (D : ℕ → V →L[ℂ] V) (m : ℕ) (x : V) (N : ℕ) (t : ℝ) : V := ∑ n ∈ Finset.range (N + 1), part U D m x n t

theorem head_in (h : Steps U P D g) {m : ℕ} {x : V} (hx : P m x = x) (N : ℕ) (t : ℝ) : P (m + N) (head U D m x N t) = head U D m x N t := by
  rw [head, map_sum]
  exact Finset.sum_congr rfl fun n hn => keep h (by have := Finset.mem_range.mp hn; omega) ((part_any h hx n).2 t)

theorem head_moves (h : Steps U P D g) {m : ℕ} {x : V} (hx : P m x = x) (N : ℕ) (t : ℝ) : HasDerivAt (head U D m x N) (run U (D (m + N)) t (head U D m x N t - part U D m x N t)) t := by
  have e : head U D m x N = fun t => (∑ n ∈ Finset.range N, part U D m x (n + 1) t) + x := funext fun t => Finset.sum_range_succ' _ _
  have e' : head U D m x N t - part U D m x N t = ∑ n ∈ Finset.range N, part U D m x n t := by rw [head, Finset.sum_range_succ, add_sub_cancel_right]
  rw [e', e, map_sum]
  refine (HasDerivAt.fun_sum fun n hn => ?_).add_const x
  rw [run_less h (by have := Finset.mem_range.mp hn; omega : m + n ≤ m + N) ((part_any h hx n).2 t)]
  exact part_moves h hx n t

theorem head_le (h : Steps U P D g) (m : ℕ) (x : V) (N : ℕ) {t τ : ℝ} (ht : |t| ≤ τ) : ‖head U D m x N t‖ ≤ (∑' n, bound g m τ n) * ‖x‖ := by
  have τ0 := (abs_nonneg t).trans ht
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => part_le h m x n ht).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((bound_adds (g_nonneg h) m τ0).sum_le_tsum _ fun n _ => bound_nonneg (g_nonneg h) m τ0 n) (norm_nonneg _)

omit [CompleteSpace V] in
theorem head_start {m : ℕ} {x : V} (N : ℕ) : head U D m x N 0 = x := by
  rw [head, Finset.sum_range_succ']
  have : ∀ n ∈ Finset.range N, part U D m x (n + 1) 0 = 0 := fun n _ => intervalIntegral.integral_same
  rw [Finset.sum_eq_zero this, zero_add]
  rfl

/-- The equation for a path `z` that is also pushed by a source `s`, cut at every number. -/
def Pushed (U : ℝ → V ≃ₗᵢ[ℂ] V) (P D : ℕ → V →L[ℂ] V) (z s : ℝ → V) : Prop := ∀ (L : ℕ) (t : ℝ), HasDerivAt (fun t => P L (z t)) (run U (adjoint (D L)) t (z t) + P L (s t)) t

/-- **What a solution keeps.** Let `z` be any path that obeys the equation with the source `s`. Its inner product with a solution changes only by the source. -/
theorem sol_keeps (h : Steps U P D g) {m : ℕ} {x : V} (hx : P m x = x) {z s : ℝ → V} (zc : Continuous z) (sc : Continuous s) (hz : Pushed U P D z s) (t : ℝ) :
    ⟪sol U D m x t, z t⟫_ℂ = ⟪x, z 0⟫_ℂ + ∫ r in (0 : ℝ)..t, ⟪sol U D m x r, s r⟫_ℂ := by
  have g0 := g_nonneg h
  set τ := |t| with hτ
  have τ0 : 0 ≤ τ := abs_nonneg t
  have hc : ∀ N, Continuous (head U D m x N) := fun N => continuous_finset_sum _ fun n _ => part_cont h m x n
  have ic : ∀ N, Continuous fun r => ⟪head U D m x N r, s r⟫_ℂ := fun N => (hc N).inner sc
  set F : ℕ → ℝ → ℂ := fun N t => ⟪head U D m x N t, z t⟫_ℂ - ∫ r in (0 : ℝ)..t, ⟪head U D m x N r, s r⟫_ℂ with hF
  have d : ∀ N t, HasDerivAt (F N) (-⟪run U (D (m + N + 1)) t (part U D m x N t), z t⟫_ℂ) t := fun N t => by
    have inP : ∀ t, P (m + N + 1) (head U D m x N t) = head U D m x N t := fun t => keep h (by omega) (head_in h hx N t)
    have e : (fun t => ⟪head U D m x N t, z t⟫_ℂ) = fun t => ⟪head U D m x N t, P (m + N + 1) (z t)⟫_ℂ := funext fun t => by
      rw [← adjoint_inner_left, h.self, inP]
    have a := (head_moves h hx N t).inner ℂ (hz (m + N + 1) t)
    rw [← e] at a
    have b := intervalIntegral.integral_hasDerivAt_right ((ic N).intervalIntegrable 0 t) (ic N).stronglyMeasurable.stronglyMeasurableAtFilter (ic N).continuousAt
    refine (a.sub b).congr_deriv ?_
    have pin : P (m + N) (head U D m x N t - part U D m x N t) = head U D m x N t - part U D m x N t := by rw [map_sub, head_in h hx, (part_any h hx N).2]
    have q : ⟪run U (D (m + N)) t (head U D m x N t - part U D m x N t), P (m + N + 1) (z t)⟫_ℂ = ⟪run U (D (m + N + 1)) t (head U D m x N t - part U D m x N t), z t⟫_ℂ := by
      rw [run_less h (by omega : m + N ≤ m + N + 1) pin, ← adjoint_inner_left, h.self, run_up h le_rfl]
    rw [q, inner_add_right, run_sym, ← adjoint_inner_left, h.self, inP, map_sub, inner_sub_left]
    ring
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -τ) (b := τ)).exists_bound_of_continuousOn zc.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith, τ0⟩)
  have small : ∀ N, ‖F N t - F N 0‖ ≤ g * √((m + N + 1 : ℕ) + 1) * bound g m τ N * ‖x‖ * B * ‖t - 0‖ := fun N => by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (-τ) τ) (fun r _ => (d N r).hasDerivWithinAt) (fun r hr => ?_) (convex_Icc _ _) ⟨by linarith, τ0⟩ (abs_le.mp le_rfl)
    rw [norm_neg]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hB r hr) (norm_nonneg _) (by have := bound_nonneg g0 m τ0 N; positivity))
    rw [mul_assoc]
    exact ((run U (D (m + N + 1)) r).le_of_opNorm_le (run_norm h _ r) _).trans (mul_le_mul_of_nonneg_left (part_le h m x N (abs_le.mpr hr)) (by positivity))
  have gone : Tendsto (fun N => g * √((m + N + 1 : ℕ) + 1) * bound g m τ N * ‖x‖ * B * ‖t - 0‖) atTop (𝓝 0) := by
    have a := (((bound_more g0 m τ0).const_mul 2).mul_const (‖x‖ * B * ‖t - 0‖))
    rw [mul_zero, zero_mul] at a
    refine squeeze_zero (fun N => by have := bound_nonneg g0 m τ0 N; positivity) (fun N => ?_) a
    have r : √((m + N + 1 : ℕ) + 1 : ℝ) ≤ 2 * √((m + N : ℕ) + 1) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r g0) (mul_nonneg (bound_nonneg g0 m τ0 N) (by positivity : 0 ≤ ‖x‖ * B * ‖t - 0‖))
    calc _ = g * √((m + N + 1 : ℕ) + 1) * (bound g m τ N * (‖x‖ * B * ‖t - 0‖)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hl : ∀ r, Tendsto (fun N => head U D m x N r) atTop (𝓝 (sol U D m x r)) := fun r => (sol_sum h m x r).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have l1 : Tendsto (fun N => ∫ r in (0 : ℝ)..t, ⟪head U D m x N r, s r⟫_ℂ) atTop (𝓝 (∫ r in (0 : ℝ)..t, ⟪sol U D m x r, s r⟫_ℂ)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -τ) (b := τ)).exists_bound_of_continuousOn sc.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' n, bound g m τ n) * ‖x‖ * C) (Eventually.of_forall fun N => (ic N).aestronglyMeasurable) (Eventually.of_forall fun N => Eventually.of_forall fun r hr => ?_) intervalIntegrable_const (Eventually.of_forall fun r _ => (hl r).inner tendsto_const_nhds)
    have k := head_le h m x N (within hr)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul k (hC r (abs_le.mp (within hr))) (norm_nonneg _) ((norm_nonneg _).trans k))
  have l2 : Tendsto (fun N => F N t) atTop (𝓝 (⟪sol U D m x t, z t⟫_ℂ - ∫ r in (0 : ℝ)..t, ⟪sol U D m x r, s r⟫_ℂ)) := ((hl t).inner tendsto_const_nhds).sub l1
  have l3 : Tendsto (fun N => F N t - F N 0) atTop (𝓝 0) := squeeze_zero_norm small gone
  have z0 : ∀ N, F N 0 = ⟪x, z 0⟫_ℂ := fun N => by
    show ⟪head U D m x N 0, z 0⟫_ℂ - ∫ r in (0 : ℝ)..0, ⟪head U D m x N r, s r⟫_ℂ = _
    rw [head_start, intervalIntegral.integral_same, sub_zero]
  simp only [z0] at l3
  have := tendsto_nhds_unique l3 (l2.sub_const _)
  linear_combination -this

#print axioms seen_at
#print axioms seen_norm
#print axioms seen_cont
#print axioms seen_along
#print axioms g_nonneg
#print axioms keep
#print axioms less'
#print axioms up'
#print axioms sym'
#print axioms cut
#print axioms calm'
#print axioms run_less
#print axioms run_up
#print axioms run_cut
#print axioms run_sym
#print axioms run_norm
#print axioms part_cont
#print axioms part_any
#print axioms part_zero
#print axioms part_moves
#print axioms part_le
#print axioms bound_nonneg
#print axioms bound_adds
#print axioms bound_more
#print axioms sol_sum
#print axioms sol_cont
#print axioms within
#print axioms sol_start
#print axioms sol_cut
#print axioms head_in
#print axioms head_moves
#print axioms head_le
#print axioms head_start
#print axioms sol_keeps
end Openlaw
