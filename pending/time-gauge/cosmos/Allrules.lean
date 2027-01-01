import Evenspace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- **Time on a lattice whose places act on one another: a history that keeps every rule true.**

In `Gravitytime` the curvature of space at a place is any function of the metrics at all places. `Latticegravity` writes the curvature and the momentum rules out with the differences between neighbours. Then each place acts on its neighbours, and the rules of this lattice do not close: from rules that are true at one moment it does not follow that they are true at the next. So it must be asked whether there is any history at all on which every rule stays true. This file gives a family of them, with expanding universes among them, and states the theorem on time for it.

**What is proved.**
1. Space is the same at all places and its axes have the lengths `exp (b 0)`, `exp (b 1)`, `exp (b 2)`. The lapse is the volume of a cell. If `b` and the momenta `k` solve `b' = k - (∑ k)/2` and `k' = -2Λ exp (2 ∑ b)`, this is a history of the equations of gravity on the lattice, with the forces between the places (`stretch_moves`).
2. If the rule `∑ k² - (∑ k)²/2 + 2Λ exp (2 ∑ b) = 0` is true at the start, it stays true (`stays`). Then the rule of every place and the three momentum rules of every place are true at every moment (`stretch_time`, first two parts).
3. Every state that obeys all equations of the lattice without time, and that is not small beside this history, contains time along it: what it says about the bodies at the moment `t` is `exp (- i τ ∑ H)` on what it says at the start, up to the error of `Gravitytime.gravity_ages`. `τ` is the time that relativity gives to a body at rest (`stretch_time`, last part).
4. Examples: Kasner's universe, which has no cosmological constant and stretches at three different rates (`kasner`), and a universe that grows at a constant rate because of a cosmological constant (`growing`, `growing_age`).

**What this does not show.** It is not shown that a state other than zero obeys all equations of this lattice. Bodies at different places get the same age here, because the lapse is the same at all places. A lapse that changes from place to place bends space, and then the rules of this lattice need not stay true. The content does not act back on the history in this order of the approximation. -/
namespace Allrules
open scoped InnerProductSpace
open Set Function Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Anylapse Anygoes Strongweak Placegravity Gravitytime Latticegravity

/-- A metric or a momentum with nothing beside the diagonal. -/
def drawn (d : Fin 3 → ℝ) (P : Pair) : ℝ := if P.1.1 = P.1.2 then d P.1.1 else 0

theorem sym_drawn (d : Fin 3 → ℝ) : sym (drawn d) = Matrix.diagonal d := by
  ext a b
  rw [sym_apply, drawn]
  fin_cases a <;> fin_cases b <;> simp [pair]

theorem mom_drawn (d : Fin 3 → ℝ) : mom (drawn d) = Matrix.diagonal d := by
  ext a b
  rw [mom_apply, drawn]
  fin_cases a <;> fin_cases b <;> simp [pair]

theorem drawn_pos {d : Fin 3 → ℝ} (h : ∀ a, 0 < d a) : Pos (sym (drawn d)) := fun v v0 => by
  rw [sym_drawn]
  have e : ∑ a, ∑ b, v a * (Matrix.diagonal d : Matrix (Fin 3) (Fin 3) ℝ) a b * v b = ∑ a, d a * v a ^ 2 := Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hb)]; ring) fun h => absurd (Finset.mem_univ a) h, Matrix.diagonal_apply_eq]
    ring
  rw [e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp v0
  exact Finset.sum_pos' (fun a _ => mul_nonneg (h a).le (sq_nonneg _)) ⟨i, Finset.mem_univ i, mul_pos (h i) (by have : v i ≠ 0 := hi; positivity)⟩

theorem det_drawn (d : Fin 3 → ℝ) : (sym (drawn d)).det = d 0 * d 1 * d 2 := by
  rw [sym_drawn, Matrix.det_diagonal, Fin.prod_univ_three]

/-- DeWitt's form without the factor `1/√g`. -/
noncomputable def core (g π ρ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (π * g * ρ * g).trace - (π * g).trace * (ρ * g).trace / 2

theorem core_diag (g w : Fin 3 → ℝ) (π : Matrix (Fin 3) (Fin 3) ℝ) : core (Matrix.diagonal g) π (Matrix.diagonal w) = ∑ a, π a a * (g a * (w a * g a - (∑ b, w b * g b) / 2)) := by
  simp only [core, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Fin.sum_univ_three]
  ring

theorem unit_diag (P : Pair) (a : Fin 3) : unit P a a = if pair a a = P then 1 else 0 := by
  rw [unit, mom_apply, if_pos rfl, Pi.single_apply]

theorem unit_sum (P : Pair) (f : Fin 3 → ℝ) : ∑ a, unit P a a * f a = drawn f P := by
  simp only [unit_diag, drawn]
  obtain ⟨⟨a, b⟩, h⟩ := P
  simp only [pair, Subtype.mk.injEq, Prod.mk.injEq, min_self, max_self]
  by_cases e : a = b
  · subst e
    simp
  · rw [if_neg e]
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg fun k => e (k.1.symm.trans k.2), zero_mul]

/-- `√g` times Hamilton's rule without curvature, written out for a momentum with nothing beside the diagonal. -/
theorem rule_out (Λ : ℝ) (w : Fin 3 → ℝ) {u : Pair → ℝ} (h : Pos (sym u)) : √(sym u).det * Evenspace.flatrule Λ (drawn w) u
    = (w 0 * u (pair 0 0)) ^ 2 + (w 1 * u (pair 1 1)) ^ 2 + (w 2 * u (pair 2 2)) ^ 2 + 2 * (w 0 * w 1) * u (pair 0 1) ^ 2 + 2 * (w 0 * w 2) * u (pair 0 2) ^ 2 + 2 * (w 1 * w 2) * u (pair 1 2) ^ 2
      - (w 0 * u (pair 0 0) + w 1 * u (pair 1 1) + w 2 * u (pair 2 2)) ^ 2 / 2 + 2 * Λ * (sym u).det := by
  have p : 0 < (sym u).det := det_pos (X := Unit) (q := Evenspace.even u) (Evenspace.even_in h) ()
  have r : √(sym u).det ≠ 0 := (Real.sqrt_pos.mpr p).ne'
  have s : √(sym u).det * √(sym u).det = (sym u).det := Real.mul_self_sqrt p.le
  have f : √(sym u).det * form (sym u) (mom (drawn w)) (mom (drawn w)) = core (sym u) (mom (drawn w)) (mom (drawn w)) := by
    rw [form, ← mul_assoc, mul_inv_cancel₀ r, one_mul, core]
  have c : core (sym u) (mom (drawn w)) (mom (drawn w)) = (w 0 * u (pair 0 0)) ^ 2 + (w 1 * u (pair 1 1)) ^ 2 + (w 2 * u (pair 2 2)) ^ 2 + 2 * (w 0 * w 1) * u (pair 0 1) ^ 2 + 2 * (w 0 * w 2) * u (pair 0 2) ^ 2 + 2 * (w 1 * w 2) * u (pair 1 2) ^ 2
      - (w 0 * u (pair 0 0) + w 1 * u (pair 1 1) + w 2 * u (pair 2 2)) ^ 2 / 2 := by
    rw [mom_drawn, core]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, sym_apply]
    simp
    rw [Placegravity.pair_comm 1 0, Placegravity.pair_comm 2 0, Placegravity.pair_comm 2 1]
    ring
  rw [Evenspace.flatrule, mul_add, f, c]
  linear_combination (2 * Λ) * s

/-- The slope of the function in `rule_out` along a line that starts at a metric with nothing beside the diagonal. -/
theorem slope_out (Λ : ℝ) (w : Fin 3 → ℝ) {A B C D E F : ℝ → ℝ} {a b c d e f : ℝ} (hA : HasDerivAt A a 0) (hB : HasDerivAt B b 0) (hC : HasDerivAt C c 0) (hD : HasDerivAt D d 0) (hE : HasDerivAt E e 0) (hF : HasDerivAt F f 0)
    (D0 : D 0 = 0) (E0 : E 0 = 0) (F0 : F 0 = 0) :
    HasDerivAt (fun t => (w 0 * A t) ^ 2 + (w 1 * B t) ^ 2 + (w 2 * C t) ^ 2 + 2 * (w 0 * w 1) * D t ^ 2 + 2 * (w 0 * w 2) * E t ^ 2 + 2 * (w 1 * w 2) * F t ^ 2
        - (w 0 * A t + w 1 * B t + w 2 * C t) ^ 2 / 2 + 2 * Λ * (A t * B t * C t + 2 * D t * E t * F t - A t * F t ^ 2 - B t * E t ^ 2 - C t * D t ^ 2))
      (2 * w 0 * (w 0 * A 0) * a + 2 * w 1 * (w 1 * B 0) * b + 2 * w 2 * (w 2 * C 0) * c - (w 0 * A 0 + w 1 * B 0 + w 2 * C 0) * (w 0 * a + w 1 * b + w 2 * c) + 2 * Λ * (a * B 0 * C 0 + A 0 * b * C 0 + A 0 * B 0 * c)) 0 := by
  have sq : ∀ {G : ℝ → ℝ} {g : ℝ}, HasDerivAt G g 0 → HasDerivAt (fun t => G t ^ 2) (2 * G 0 * g) 0 := fun {G g} h => by simpa using h.pow 2
  have one := ((((sq (hA.const_mul (w 0))).add (sq (hB.const_mul (w 1)))).add (sq (hC.const_mul (w 2)))).add ((sq hD).const_mul (2 * (w 0 * w 1)))).add ((sq hE).const_mul (2 * (w 0 * w 2)))
  have two := (one.add ((sq hF).const_mul (2 * (w 1 * w 2)))).sub ((sq (((hA.const_mul (w 0)).add (hB.const_mul (w 1))).add (hC.const_mul (w 2)))).div_const 2)
  have three := ((((hA.mul hB).mul hC).add (((hD.const_mul 2).mul hE).mul hF)).sub (hA.mul (sq hF))).sub (hB.mul (sq hE))
  refine (two.add ((three.sub (hC.mul (sq hD))).const_mul (2 * Λ))).congr_deriv ?_
  simp only [D0, E0, F0, Pi.add_apply, Pi.mul_apply]
  ring

/-- The force of this function at a metric with nothing beside the diagonal. -/
theorem rule_force (Λ : ℝ) (w g : Fin 3 → ℝ) (h : ∀ a, 0 < g a) (P : Pair) : hill (fun u => √(sym u).det * Evenspace.flatrule Λ (drawn w) u) (drawn g) P
    = drawn (fun a => 2 * w a * (w a * g a) - (∑ b, w b * g b) * w a + 2 * Λ * (g 0 * g 1 * g 2 / g a)) P := by
  have pos := drawn_pos h
  have s : DifferentiableAt ℝ (fun u => √(sym u).det * Evenspace.flatrule Λ (drawn w) u) (drawn g) :=
    ((Evenspace.scale_smooth.mul (Evenspace.flatrule_smooth (m := 1) Λ (drawn w))).contDiffAt (Evenspace.good_open.mem_nhds pos)).differentiableAt le_rfl
  refine (Evenspace.line s (along P)).unique ?_
  have c : ∀ a b, HasDerivAt (fun t : ℝ => (drawn g + t • along P) (pair a b)) (along P (pair a b)) 0 := fun a b => by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (along P (pair a b))).const_add (drawn g (pair a b))
    simpa using this
  have z : ∀ a b, (drawn g + (0 : ℝ) • along P) (pair a b) = drawn g (pair a b) := fun a b => by rw [zero_smul, add_zero]
  have near : (fun t : ℝ => √(sym (drawn g + t • along P)).det * Evenspace.flatrule Λ (drawn w) (drawn g + t • along P)) =ᶠ[nhds 0] fun t =>
      (w 0 * (drawn g + t • along P) (pair 0 0)) ^ 2 + (w 1 * (drawn g + t • along P) (pair 1 1)) ^ 2 + (w 2 * (drawn g + t • along P) (pair 2 2)) ^ 2
        + 2 * (w 0 * w 1) * (drawn g + t • along P) (pair 0 1) ^ 2 + 2 * (w 0 * w 2) * (drawn g + t • along P) (pair 0 2) ^ 2 + 2 * (w 1 * w 2) * (drawn g + t • along P) (pair 1 2) ^ 2
        - (w 0 * (drawn g + t • along P) (pair 0 0) + w 1 * (drawn g + t • along P) (pair 1 1) + w 2 * (drawn g + t • along P) (pair 2 2)) ^ 2 / 2
        + 2 * Λ * ((drawn g + t • along P) (pair 0 0) * (drawn g + t • along P) (pair 1 1) * (drawn g + t • along P) (pair 2 2)
          + 2 * (drawn g + t • along P) (pair 0 1) * (drawn g + t • along P) (pair 0 2) * (drawn g + t • along P) (pair 1 2)
          - (drawn g + t • along P) (pair 0 0) * (drawn g + t • along P) (pair 1 2) ^ 2 - (drawn g + t • along P) (pair 1 1) * (drawn g + t • along P) (pair 0 2) ^ 2 - (drawn g + t • along P) (pair 2 2) * (drawn g + t • along P) (pair 0 1) ^ 2) := by
    have ct : ContinuousAt (fun t : ℝ => drawn g + t • along P) 0 := by fun_prop
    have mem : ∀ᶠ t in nhds (0 : ℝ), (drawn g + t • along P) ∈ Evenspace.good := ct.eventually (Evenspace.good_open.mem_nhds (by show drawn g + (0 : ℝ) • along P ∈ _; rw [zero_smul, add_zero]; exact pos))
    filter_upwards [mem] with t ht
    rw [rule_out Λ w ht, det_sym]
  refine HasDerivAt.congr_of_eventuallyEq ?_ near
  have o : ∀ a b, a ≠ b → drawn g (pair a b) = 0 := fun a b n => by
    have := congrFun (congrFun (sym_drawn g) a) b
    rwa [sym_apply, Matrix.diagonal_apply_ne _ n] at this
  have i : ∀ a, drawn g (pair a a) = g a := fun a => by
    have := congrFun (congrFun (sym_drawn g) a) a
    rwa [sym_apply, Matrix.diagonal_apply_eq] at this
  refine (slope_out Λ w (c 0 0) (c 1 1) (c 2 2) (c 0 1) (c 0 2) (c 1 2) (by rw [z, o 0 1 (by decide)]) (by rw [z, o 0 2 (by decide)]) (by rw [z, o 1 2 (by decide)])).congr_deriv ?_
  simp only [z, i]
  have u : ∀ a, along P (pair a a) = unit P a a := fun a => by
    rw [unit_diag, along, Pi.single_apply]
  rw [u, u, u, ← unit_sum]
  have n := fun a => (h a).ne'
  simp only [Fin.sum_univ_three]
  have n0 := n 0
  have n1 := n 1
  have n2 := n 2
  field_simp
  ring

/-! ### Histories -/

variable {X : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The metric with the lengths `exp (b a)` along the three axes. -/
noncomputable def size (b : Fin 3 → ℝ) : Fin 3 → ℝ := fun a => Real.exp (2 * b a)
/-- The momentum that goes with it. -/
noncomputable def pull (b k : Fin 3 → ℝ) : Fin 3 → ℝ := fun a => k a * Real.exp (-(2 * b a))

theorem size_pos (b : Fin 3 → ℝ) (a : Fin 3) : 0 < size b a := Real.exp_pos _

theorem pull_size (b k : Fin 3 → ℝ) (a : Fin 3) : pull b k a * size b a = k a := by
  rw [pull, size, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The volume of a cell. -/
theorem volume (b : Fin 3 → ℝ) : √(sym (drawn (size b))).det = Real.exp (∑ a, b a) := by
  have : (sym (drawn (size b))).det = Real.exp (∑ a, b a) * Real.exp (∑ a, b a) := by
    rw [det_drawn, size, size, size, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_three]
    congr 1
    ring
  rw [this, Real.sqrt_mul_self (Real.exp_pos _).le]

/-- Hamilton's rule for such a space. -/
theorem flat_value (Λ : ℝ) (b k : Fin 3 → ℝ) : Evenspace.flatrule Λ (drawn (pull b k)) (drawn (size b)) = Real.exp (-∑ a, b a) * (∑ a, k a ^ 2 - (∑ a, k a) ^ 2 / 2 + 2 * Λ * Real.exp (2 * ∑ a, b a)) := by
  rw [Evenspace.flatrule, form, volume, mom_drawn, sym_drawn]
  have : (Matrix.diagonal (pull b k) * Matrix.diagonal (size b) * Matrix.diagonal (pull b k) * Matrix.diagonal (size b)).trace - (Matrix.diagonal (pull b k) * Matrix.diagonal (size b)).trace * (Matrix.diagonal (pull b k) * Matrix.diagonal (size b)).trace / 2
      = ∑ a, k a ^ 2 - (∑ a, k a) ^ 2 / 2 := by
    rw [← core, core_diag]
    simp only [Matrix.diagonal_apply_eq, pull_size]
    have : ∀ a, pull b k a * (size b a * (k a - (∑ b, k b) / 2)) = k a ^ 2 - k a * ((∑ b, k b) / 2) := fun a => by rw [← mul_assoc, pull_size]; ring
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [this, mul_add, ← Real.exp_neg]
  congr 1
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

variable [Fintype X] [DecidableEq X]

theorem drawn_moves {d : ℝ → Fin 3 → ℝ} {d' : Fin 3 → ℝ} {s : ℝ} (h : ∀ a, HasDerivAt (fun s => d s a) (d' a) s) (P : Pair) : HasDerivAt (fun s => drawn (d s) P) (drawn d' P) s := by
  by_cases e : P.1.1 = P.1.2
  · simp only [drawn, if_pos e]
    exact h _
  · simp only [drawn, if_neg e]
    exact hasDerivAt_const _ _

/-- **Every space that is the same at all places and stretches along its three axes.** The lapse is the volume of a cell. Let the logarithms `b a` of the three lengths and the numbers `k a` move as `b' = k - (∑ k)/2` and `k' = -2Λ exp (2 ∑ b)`. Then the whole lattice moves as the equations of gravity with the curvature on the lattice say. -/
theorem stretch_moves (w : World X W) (go : Fin 3 → X ≃ X) (ε : ℝ) {T : ℝ} {b k : ℝ → Fin 3 → ℝ} (db : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => b s a) (k s a - (∑ c, k s c) / 2) s) (dk : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => k s a) (-(2 * w.Λ * Real.exp (2 * ∑ c, b s c))) s) :
    Anyhistory.Motion ((Evenspace.lattice w go ε).law (fun x q => √(met q x).det) fun _ _ => 0) T (fun s => Evenspace.even (drawn (size (b s)))) fun s => Evenspace.even (drawn (pull (b s) (k s))) := by
  refine Evenspace.even_moves w go ε (ν := fun u => √(sym u).det) Evenspace.scale_smooth (u := fun s => drawn (size (b s))) (v := fun s => drawn (pull (b s) (k s))) (fun s _ => drawn_pos (size_pos _)) (fun s hs P => ?_) fun s hs P => ?_
  · have e : 2 * √(sym (drawn (size (b s)))).det * form (sym (drawn (size (b s)))) (unit P) (mom (drawn (pull (b s) (k s)))) = drawn (fun a => 2 * (size (b s) a * (k s a - (∑ c, k s c) / 2))) P := by
      have r : √(sym (drawn (size (b s)))).det ≠ 0 := by rw [volume]; exact (Real.exp_pos _).ne'
      have f : √(sym (drawn (size (b s)))).det * form (sym (drawn (size (b s)))) (unit P) (mom (drawn (pull (b s) (k s)))) = core (sym (drawn (size (b s)))) (unit P) (mom (drawn (pull (b s) (k s)))) := by
        rw [form, ← mul_assoc, mul_inv_cancel₀ r, one_mul, core]
      rw [mul_assoc, f, sym_drawn, mom_drawn, core_diag]
      simp only [pull_size]
      rw [unit_sum]
      unfold drawn
      split_ifs <;> simp
    rw [e]
    have one : ∀ a, HasDerivAt (fun s => size (b s) a) (2 * (size (b s) a * (k s a - (∑ c, k s c) / 2))) s := fun a => ((db s hs a).const_mul 2).exp.congr_deriv (by rw [size]; ring)
    exact drawn_moves one P
  · rw [rule_force w.Λ _ _ (size_pos _)]
    have one : ∀ a, HasDerivAt (fun s => pull (b s) (k s) a) (-(2 * pull (b s) (k s) a * (pull (b s) (k s) a * size (b s) a) - (∑ c, pull (b s) (k s) c * size (b s) c) * pull (b s) (k s) a + 2 * w.Λ * (size (b s) 0 * size (b s) 1 * size (b s) 2 / size (b s) a))) s := fun a => by
      have v : size (b s) 0 * size (b s) 1 * size (b s) 2 / size (b s) a = Real.exp (2 * ∑ c, b s c) * Real.exp (-(2 * b s a)) := by
        rw [size, size, size, size, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_three]
        congr 1
        ring
      have d : HasDerivAt (fun s => Real.exp (-(2 * b s a))) _ s := ((db s hs a).const_mul 2).fun_neg.exp
      refine ((dk s hs a).mul d).congr_deriv ?_
      rw [v]
      simp only [pull_size]
      rw [pull]
      ring
    refine (drawn_moves one P).congr_deriv ?_
    unfold drawn
    split_ifs <;> simp

omit [Fintype X] in
/-- The rule at every place, for such a space. -/
theorem stretch_rule (w : World X W) (go : Fin 3 → X ≃ X) (ε : ℝ) (b k : Fin 3 → ℝ) (x : X) : (Evenspace.lattice w go ε).rule (Evenspace.even (drawn (pull b k))) (Evenspace.even (drawn (size b))) x
    = Real.exp (-∑ a, b a) * (∑ a, k a ^ 2 - (∑ a, k a) ^ 2 / 2 + 2 * w.Λ * Real.exp (2 * ∑ a, b a)) := by
  rw [Evenspace.even_rule, flat_value]

/-- **A rule that is true at the start stays true.** -/
theorem stays {Λ T : ℝ} {b k : ℝ → Fin 3 → ℝ} (db : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => b s a) (k s a - (∑ c, k s c) / 2) s) (dk : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => k s a) (-(2 * Λ * Real.exp (2 * ∑ c, b s c))) s)
    (start : ∑ a, k 0 a ^ 2 - (∑ a, k 0 a) ^ 2 / 2 + 2 * Λ * Real.exp (2 * ∑ a, b 0 a) = 0) : ∀ s ∈ Icc 0 T, ∑ a, k s a ^ 2 - (∑ a, k s a) ^ 2 / 2 + 2 * Λ * Real.exp (2 * ∑ a, b s a) = 0 := by
  have d : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => ∑ a, k s a ^ 2 - (∑ a, k s a) ^ 2 / 2 + 2 * Λ * Real.exp (2 * ∑ a, b s a)) 0 s := fun s hs => by
    have sq : ∀ {G : ℝ → ℝ} {g : ℝ}, HasDerivAt G g s → HasDerivAt (fun t => G t ^ 2) (2 * G s * g) s := fun {G g} h => by simpa using h.pow 2
    have sk := HasDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) => dk s hs a
    have sb := HasDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) => db s hs a
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) => sq (dk s hs a)).sub ((sq sk).div_const 2)).add (((sb.const_mul 2).exp).const_mul (2 * Λ)) |>.congr_deriv ?_
    simp only [Fin.sum_univ_three]
    ring
  intro s hs
  rw [← start]
  exact constant_of_has_deriv_right_zero (f := fun s => ∑ a, k s a ^ 2 - (∑ a, k s a) ^ 2 / 2 + 2 * Λ * Real.exp (2 * ∑ a, b s a)) (fun s hs => (d s hs).continuousAt.continuousWithinAt) (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) s hs

/-- **Time on a lattice whose places act on one another.** The curvature of space and the momentum rules are made from the differences between neighbours. Space is the same at all places and stretches along its three axes by any solution `b`, `k` of the two equations in `stretch_moves`, with the rule true at the start.

1. This is a history of the equations of gravity on the lattice, and all rules of all places are true at every moment of it.
2. Let a state obey the equation of every place and the momentum rules of every place. Each place has a body with a fixed energy `H x`, and these energies commute. Then what the state says about the bodies at the moment `t` of this history is `exp (- i τ ∑ H)` on what it says at the start, up to the error. Here `τ` is the integral of the lapse, which is the time that relativity gives to a body at rest. -/
theorem stretch_time [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (o : w.Good n) {H : X → W →L[ℂ] W} (own : ∀ x, ∀ q ∈ U X, w.E x q = H x) (rest : ∀ y, ∀ q ∈ U X, w.P y q = 0) (com : ∀ x y, Commute (H x) (H y)) (go : Fin 3 → X ≃ X) (ε : ℝ)
    {T : ℝ} (T0 : 0 ≤ T) {b k : ℝ → Fin 3 → ℝ} (db : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => b s a) (k s a - (∑ c, k s c) / 2) s) (dk : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => k s a) (-(2 * w.Λ * Real.exp (2 * ∑ c, b s c))) s)
    (start : ∑ a, k 0 a ^ 2 - (∑ a, k 0 a) ^ 2 / 2 + 2 * w.Λ * Real.exp (2 * ∑ a, b 0 a) = 0)
    {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    let v := Evenspace.lattice w go ε
    let L := v.law (fun x q => √(met q x).det) fun _ _ => 0
    let q₀ : ℝ → X × Pair → ℝ := fun s => Evenspace.even (drawn (size (b s)))
    let p : ℝ → X × Pair → ℝ := fun s => Evenspace.even (drawn (pull (b s) (k s)))
    Anyhistory.Motion L T q₀ p ∧ (∀ s ∈ Icc 0 T, (∀ x, v.rule (p s) (q₀ s) x = 0) ∧ ∀ y, v.rule' (p s) (q₀ s) y = 0) ∧
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ Goes L T q₀ p M c A ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ U X) ∧
      ∀ R, 0 < R → tube T R q₀ ⊆ U X → ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, v.Obeyed K Ψ →
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List (X × Pair), l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ m, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ m) →
        ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - NormedSpace.exp ℂ (-(Complex.I * ((∫ s in (0 : ℝ)..t, Real.exp (∑ a, b s a) : ℝ) : ℂ)) • ∑ x, H x) (told K R q₀ p M c A Ψ 0)‖ ≤ D / √K * B + D / √K ^ (n + 1) * m := by
  intro v L q₀ p
  have y : Anyhistory.Motion L T q₀ p := stretch_moves w go ε db dk
  refine ⟨y, fun s hs => ⟨fun x => by rw [stretch_rule, stays db dk start s hs, mul_zero], Evenspace.even_push w go ε _ _⟩, ?_⟩
  obtain ⟨M, c, A, M0, c0, -, -, g, near, h⟩ := gravity_ages (Evenspace.lattice_good o go ε) (w := v) own rest com (N := fun x q => √(met q x).det) (S := fun _ _ => 0) (fun x => root_smooth x) (fun _ => contDiffOn_const) T0 y
    (fun s _ => Evenspace.even_in (drawn_pos (size_pos _))) even₀ wide
  refine ⟨M, c, A, M0, c0, g, near, fun R R0 hR => ?_⟩
  obtain ⟨D, D0, h⟩ := h R R0 hR
  refine ⟨D, D0, fun K K1 Ψ so B B0 hB m hm t ht => ?_⟩
  have := h K K1 Ψ so B B0 hB m hm t ht
  have e : ∀ s x, √(met (q₀ s) x).det = Real.exp (∑ a, b s a) := fun s x => volume (b s)
  simp only [e] at this
  rwa [← NormedSpace.exp_sum_of_commute (𝕂 := ℂ) Finset.univ (fun x => (-(Complex.I * ((∫ s in (0 : ℝ)..t, Real.exp (∑ a, b s a) : ℝ) : ℂ))) • H x) (fun x _ z _ _ => ((com x z).smul_left _).smul_right _), ← Finset.smul_sum] at this

/-- **Kasner's universe** is such a history without a cosmological constant: the three lengths are `exp (p a * s)`, and the rule is `∑ p² = (∑ p)²`. -/
theorem kasner (p : Fin 3 → ℝ) (rule : ∑ a, p a ^ 2 = (∑ a, p a) ^ 2) : let b : ℝ → Fin 3 → ℝ := fun s a => p a * s
    let k : ℝ → Fin 3 → ℝ := fun _ a => p a - ∑ c, p c
    (∀ s a, HasDerivAt (fun s => b s a) (k s a - (∑ c, k s c) / 2) s) ∧ (∀ s a, HasDerivAt (fun s => k s a) (-(2 * 0 * Real.exp (2 * ∑ c, b s c))) s) ∧ ∑ a, k 0 a ^ 2 - (∑ a, k 0 a) ^ 2 / 2 + 2 * 0 * Real.exp (2 * ∑ a, b 0 a) = 0 := by
  refine ⟨fun s a => ((hasDerivAt_id s).const_mul (p a)).congr_deriv ?_, fun s a => (hasDerivAt_const s _).congr_deriv (by ring), ?_⟩
  · simp only [Fin.sum_univ_three]
    ring
  · simp only [Fin.sum_univ_three] at rule ⊢
    linear_combination rule

/-- **A universe that grows at the constant rate `H`** is such a history with the cosmological constant `3 H²`: the three lengths are `(1 - 3 H s) ^ (-1/3)`. In the time `τ` of a body at rest they are `exp (H τ)`. -/
theorem growing (H T : ℝ) (early : ∀ s ∈ Icc 0 T, 0 < 1 - 3 * H * s) : let b : ℝ → Fin 3 → ℝ := fun s _ => -(Real.log (1 - 3 * H * s) / 3)
    let k : ℝ → Fin 3 → ℝ := fun s _ => -(2 * H * (1 - 3 * H * s)⁻¹)
    (∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => b s a) (k s a - (∑ c, k s c) / 2) s) ∧ (∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => k s a) (-(2 * (3 * H ^ 2) * Real.exp (2 * ∑ c, b s c))) s)
      ∧ ∑ a, k 0 a ^ 2 - (∑ a, k 0 a) ^ 2 / 2 + 2 * (3 * H ^ 2) * Real.exp (2 * ∑ a, b 0 a) = 0 := by
  have d : ∀ s, HasDerivAt (fun s => 1 - 3 * H * s) (-(3 * H)) s := fun s => by simpa using ((hasDerivAt_id s).const_mul (3 * H)).const_sub 1
  have one : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => -(Real.log (1 - 3 * H * s) / 3)) (H * (1 - 3 * H * s)⁻¹) s := fun s hs => (((d s).log (early s hs).ne').div_const 3).fun_neg.congr_deriv (by rw [div_eq_mul_inv]; ring)
  have two : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => -(2 * H * (1 - 3 * H * s)⁻¹)) (-(2 * (3 * H ^ 2) * ((1 - 3 * H * s)⁻¹ * (1 - 3 * H * s)⁻¹))) s := fun s hs => (((d s).fun_inv (early s hs).ne').const_mul (2 * H)).fun_neg.congr_deriv (by rw [div_eq_mul_inv, ← inv_pow]; ring)
  refine ⟨fun s hs a => (one s hs).congr_deriv ?_, fun s hs a => (two s hs).congr_deriv ?_, ?_⟩
  · simp only [Fin.sum_univ_three]
    ring
  · have : Real.exp (2 * ∑ _c : Fin 3, -(Real.log (1 - 3 * H * s) / 3)) = (1 - 3 * H * s)⁻¹ * (1 - 3 * H * s)⁻¹ := by
      rw [Fin.sum_univ_three, show 2 * (-(Real.log (1 - 3 * H * s) / 3) + -(Real.log (1 - 3 * H * s) / 3) + -(Real.log (1 - 3 * H * s) / 3)) = -Real.log (1 - 3 * H * s) + -Real.log (1 - 3 * H * s) by ring, Real.exp_add, Real.exp_neg, Real.exp_log (early s hs)]
    rw [this]
  · simp
    ring

/-- The time of a body at rest in this universe, and the lengths in it: `exp (H τ)`. -/
theorem growing_age {H T : ℝ} (H0 : H ≠ 0) (early : ∀ s ∈ Icc 0 T, 0 < 1 - 3 * H * s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, Real.exp (∑ _a : Fin 3, -(Real.log (1 - 3 * H * s) / 3)) = -(Real.log (1 - 3 * H * t) / 3) / H := by
  have d : ∀ s, HasDerivAt (fun s => 1 - 3 * H * s) (-(3 * H)) s := fun s => by simpa using ((hasDerivAt_id s).const_mul (3 * H)).const_sub 1
  have i : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have e : ∀ s ∈ Icc 0 T, Real.exp (∑ _a : Fin 3, -(Real.log (1 - 3 * H * s) / 3)) = (1 - 3 * H * s)⁻¹ := fun s hs => by
    rw [Fin.sum_univ_three, show -(Real.log (1 - 3 * H * s) / 3) + -(Real.log (1 - 3 * H * s) / 3) + -(Real.log (1 - 3 * H * s) / 3) = -Real.log (1 - 3 * H * s) by ring, Real.exp_neg, Real.exp_log (early s hs)]
  rw [intervalIntegral.integral_congr fun s hs => e s (i hs),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -(Real.log (1 - 3 * H * s) / 3) / H) (fun s hs => ((((d s).log (early s (i hs)).ne').div_const 3).fun_neg.div_const H).congr_deriv (by field_simp))
      (ContinuousOn.intervalIntegrable fun s hs => ((d s).continuousAt.inv₀ (early s (i hs)).ne').continuousWithinAt)]
  simp

#print axioms sym_drawn
#print axioms mom_drawn
#print axioms drawn_pos
#print axioms det_drawn
#print axioms core_diag
#print axioms unit_diag
#print axioms unit_sum
#print axioms rule_out
#print axioms slope_out
#print axioms rule_force
#print axioms size_pos
#print axioms pull_size
#print axioms volume
#print axioms flat_value
#print axioms drawn_moves
#print axioms stretch_moves
#print axioms stretch_rule
#print axioms stays
#print axioms stretch_time
#print axioms kasner
#print axioms growing
#print axioms growing_age
end Allrules
