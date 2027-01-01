import Strongweak
import Anyhistory
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- **The equations without time of general relativity on finitely many places.**

`Anytime.any_time` is about one equation without time with any metric on the space of the heavy variables, any shift, any potential and any bounded energy of the content. Here it is said with formulas that the equation of Wheeler and DeWitt at one place is such an equation, if space has finitely many places `x : X`.

The heavy variables are the six numbers `g_ab (x)`, `a ≤ b`, of the metric of space at each place (`met`). `U` is the set where this metric is positive at every place. The units are those of this study: Hamilton's function is `∑ G p p + 2 ∑ b p + V`, the equation is `G p p + 2 b p + V + 2 h / K = 0`, and a history moves with half of Hamilton's function (`Anyhistory.Motion`). With `16 π G = c = 1`, the momenta counted in units of `K`, and a cell of coordinate volume one at each place, Hamilton's function of the place `x` with the lapse one is that of Arnowitt, Deser and Misner,

`(1/√g) (π^ab π_ab - π² / 2) - √g (R - 2Λ)`.

`p (x, (a, b))` is the momentum of the coordinate `g_ab (x)`. For `a < b` this coordinate stands twice in the matrix of the metric, so `π^ab` is half of this momentum (`mom`).

**What is given and not derived.** The curvature `R` of space at the place `x` is here any function of the metrics at all places that is smooth in `U`. No curvature on a lattice is derived. The same holds for the shift `b`, for the terms `a`, `r`, `d` of the order of the factors, for the energy `h` of the content at `x`, and for the equations with one slope (`push_fine`) that stand for the momentum constraints.

**What is proved.**
1. `U` is open and contains the flat metric (`U_open`, `flat_mem`). A symmetric matrix is positive exactly if its three leading minors are positive (`pos_iff`). For the smoothness only `det g > 0` is used (`det_pos`).
2. DeWitt's metric at one place is a symmetric matrix with six rows (`six`, `six_even`) and is smooth in `U` (`six_smooth`). Its quadratic form is `(1/√g) (tr (π g π g) - (tr π g)² / 2)` (`six_form`), and this is `(1/√g) ∑ (g_ac g_bd + g_ad g_bc - g_ab g_cd) π^ab π^cd / 2` (`form_index`). It is negative for `π = g⁻¹`, the direction of the size, and positive for a direction of the shape (`form_inv`, `form_shape`, `two_signs`).
3. The coefficients of the equation of each place are `Strongweak.Fine` in `U` (`place_fine`). Its Hamilton function is the one above (`place_ham`), and `place_speed` is the speed of the metric. An equation with one slope is `Fine` as well, and its Hamilton function is `2 ∑ β p` (`push_fine`, `push_ham`).
4. So there is for each place a law that is smooth everywhere and has this Hamilton function in a given compact part `k` of `U`. A state that solves the usual equation of every place in `U` is in `k` the same as one continuous state that obeys all these laws in `k` (`fine_whole`, `gravity_laws`). `Anylapse.many_times` is about such laws and such a state.
5. A check of the constants. For the metric `a² δ_ab` and the momentum `π^ab = (pa / 6a) δ^ab`, Hamilton's function of a place is `-pa² / (24 a) - a³ (R - 2Λ)`, and the speed of `g_aa` is `-pa / 12`. With the content `a³ ρ` this gives `3 (ȧ / a)² = Λ - R / 2 + ρ / 2` (`friedmann_ham`, `friedmann_speed`, `friedmann`). With `R = 6 k / a²` and `8 π G = 1 / 2` this is Friedmann's equation.

**What this does not show.** Only the term with the momenta is that of relativity. It is exact, because it has no slopes in space. The potential and the momentum constraints have slopes in space, and here they are free functions. So everything in this file holds for any potential, and nothing uses Einstein's equations in space. The histories of `place_ham` are close to Einstein's equations only as far as the chosen `R` and `β` are close to the curvature and the divergence of the continuum, and nothing is proved about that.

In the continuum the equations of the places agree with each other: the bracket of two of them is a sum of them. For the known choices on a lattice this is not so. So it is not shown that a state other than zero solves the equations of all places, and there may be none. `gravity_laws` starts from such a state. For the same reason a history of a sum `∑ N C` with the total zero need not keep each `C x` zero, and the histories of two choices of the lapses are not two ways to cut one spacetime. `any_time` for one sum with one choice of the lapses and the shift needs none of this. It is then a theorem about that one equation.

No limit of many places is taken, and the bound of `any_time` depends on the number of heavy variables and on `k`. `k` stays away from the metrics with size zero. All parts of the metric are heavy variables here, also the waves of gravity. It is shown that DeWitt's metric has both signs, and not that exactly one of the six directions at a place is negative. No order of the factors is chosen. The check with Friedmann's universe is at one point: it gives the value of Hamilton's function and the speed of the metric there. It is not shown that a metric that is the same in all directions stays so along a history. -/
namespace Placegravity
open scoped InnerProductSpace
open Set Function Anylaw Strongweak Anyhistory

/-! ### Part A. The metric of space at the places -/

/-- The six pairs `a ≤ b` of directions of space. -/
abbrev Pair := {p : Fin 3 × Fin 3 // p.1 ≤ p.2}

/-- The pair that belongs to two directions, in any order. -/
def pair (a b : Fin 3) : Pair := ⟨(min a b, max a b), min_le_max⟩

/-- The symmetric matrix with the six entries `u`. -/
def sym (u : Pair → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => u (pair a b)

theorem sym_apply (u : Pair → ℝ) (a b : Fin 3) : sym u a b = u (pair a b) := rfl

theorem pair_comm (a b : Fin 3) : pair a b = pair b a := Subtype.ext (Prod.ext (min_comm a b) (max_comm a b))

theorem sym_even (u : Pair → ℝ) (a b : Fin 3) : sym u a b = sym u b a := by rw [sym_apply, sym_apply, pair_comm]

/-- The matrix is positive: `∑ v g v > 0` for every `v` that is not zero. -/
def Pos (g : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ a, ∑ b, v a * g a b * v b

theorem det_sym (u : Pair → ℝ) : (sym u).det = u (pair 0 0) * u (pair 1 1) * u (pair 2 2) + 2 * u (pair 0 1) * u (pair 0 2) * u (pair 1 2)
    - u (pair 0 0) * u (pair 1 2) ^ 2 - u (pair 1 1) * u (pair 0 2) ^ 2 - u (pair 2 2) * u (pair 0 1) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [sym_apply, pair_comm 1 0, pair_comm 2 0, pair_comm 2 1]
  ring

theorem quad_sym (u : Pair → ℝ) (v : Fin 3 → ℝ) : ∑ a, ∑ b, v a * sym u a b * v b = u (pair 0 0) * v 0 ^ 2 + u (pair 1 1) * v 1 ^ 2 + u (pair 2 2) * v 2 ^ 2
    + 2 * u (pair 0 1) * v 0 * v 1 + 2 * u (pair 0 2) * v 0 * v 2 + 2 * u (pair 1 2) * v 1 * v 2 := by
  simp only [Fin.sum_univ_three, sym_apply, pair_comm 1 0, pair_comm 2 0, pair_comm 2 1]
  ring

/-- **A symmetric matrix is positive exactly if its three leading minors are positive.** -/
theorem pos_iff (u : Pair → ℝ) : Pos (sym u) ↔ 0 < u (pair 0 0) ∧ 0 < u (pair 0 0) * u (pair 1 1) - u (pair 0 1) ^ 2 ∧ 0 < (sym u).det := by
  rw [det_sym]
  constructor
  · intro h
    have h₁ : 0 < u (pair 0 0) := by
      have := h ![1, 0, 0] (fun e => by simpa using congrFun e 0)
      rw [quad_sym] at this
      simpa using this
    have h₂ : 0 < u (pair 0 0) * u (pair 1 1) - u (pair 0 1) ^ 2 := by
      have := h ![-u (pair 0 1), u (pair 0 0), 0] (fun e => h₁.ne' (by simpa using congrFun e 1))
      rw [quad_sym] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
      have e : u (pair 0 0) * (u (pair 0 0) * u (pair 1 1) - u (pair 0 1) ^ 2) = u (pair 0 0) * (-u (pair 0 1)) ^ 2 + u (pair 1 1) * u (pair 0 0) ^ 2 + u (pair 2 2) * 0 ^ 2 + 2 * u (pair 0 1) * (-u (pair 0 1)) * u (pair 0 0) + 2 * u (pair 0 2) * (-u (pair 0 1)) * 0 + 2 * u (pair 1 2) * u (pair 0 0) * 0 := by ring
      rw [← e] at this
      exact (mul_pos_iff_of_pos_left h₁).mp this
    refine ⟨h₁, h₂, ?_⟩
    have := h ![u (pair 0 1) * u (pair 1 2) - u (pair 1 1) * u (pair 0 2), u (pair 0 1) * u (pair 0 2) - u (pair 0 0) * u (pair 1 2), u (pair 0 0) * u (pair 1 1) - u (pair 0 1) ^ 2] (fun e => h₂.ne' (by simpa using congrFun e 2))
    rw [quad_sym] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
    refine (mul_pos_iff_of_pos_left h₂).mp (lt_of_lt_of_eq this ?_)
    ring
  · rintro ⟨h₁, h₂, h₃⟩ v v0
    rw [quad_sym]
    by_contra neg
    rw [not_lt] at neg
    set A := u (pair 0 0)
    set B := u (pair 1 1)
    set C := u (pair 2 2)
    set D := u (pair 0 1)
    set E := u (pair 0 2)
    set F := u (pair 1 2)
    have key : A * (A * B - D ^ 2) * (A * v 0 ^ 2 + B * v 1 ^ 2 + C * v 2 ^ 2 + 2 * D * v 0 * v 1 + 2 * E * v 0 * v 2 + 2 * F * v 1 * v 2)
        = (A * B - D ^ 2) * (A * v 0 + D * v 1 + E * v 2) ^ 2 + ((A * B - D ^ 2) * v 1 + (A * F - D * E) * v 2) ^ 2 + A * (A * B * C + 2 * D * E * F - A * F ^ 2 - B * E ^ 2 - C * D ^ 2) * v 2 ^ 2 := by ring
    have le : A * (A * B - D ^ 2) * (A * v 0 ^ 2 + B * v 1 ^ 2 + C * v 2 ^ 2 + 2 * D * v 0 * v 1 + 2 * E * v 0 * v 2 + 2 * F * v 1 * v 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos h₁ h₂).le neg
    rw [key] at le
    have t₁ : 0 ≤ (A * B - D ^ 2) * (A * v 0 + D * v 1 + E * v 2) ^ 2 := mul_nonneg h₂.le (sq_nonneg _)
    have t₂ : 0 ≤ ((A * B - D ^ 2) * v 1 + (A * F - D * E) * v 2) ^ 2 := sq_nonneg _
    have t₃ : 0 ≤ A * (A * B * C + 2 * D * E * F - A * F ^ 2 - B * E ^ 2 - C * D ^ 2) * v 2 ^ 2 := mul_nonneg (mul_pos h₁ h₃).le (sq_nonneg _)
    have z₂ : v 2 = 0 := by
      have : A * (A * B * C + 2 * D * E * F - A * F ^ 2 - B * E ^ 2 - C * D ^ 2) * v 2 ^ 2 = 0 := by linarith
      simpa [(mul_pos h₁ h₃).ne'] using this
    have z₁ : v 1 = 0 := by
      have : ((A * B - D ^ 2) * v 1 + (A * F - D * E) * v 2) ^ 2 = 0 := by linarith
      rw [z₂, mul_zero, add_zero] at this
      simpa [h₂.ne'] using this
    have z₀ : v 0 = 0 := by
      have : (A * B - D ^ 2) * (A * v 0 + D * v 1 + E * v 2) ^ 2 = 0 := by linarith
      rw [z₂, z₁, mul_zero, mul_zero, add_zero, add_zero] at this
      simpa [h₂.ne', h₁.ne'] using this
    exact v0 (funext fun i => by fin_cases i <;> assumption)

/-! ### The heavy variables and the open set -/

variable {X : Type*}

/-- The metric of space at the place `x`. The heavy variables are the six numbers `g_ab (x)` with `a ≤ b`, for each place `x`. -/
def met (q : X × Pair → ℝ) (x : X) : Matrix (Fin 3) (Fin 3) ℝ := sym fun P => q (x, P)

theorem met_apply (q : X × Pair → ℝ) (x : X) (a b : Fin 3) : met q x a b = q (x, pair a b) := rfl

/-- **The open set `U`**: the metric of space is positive at every place. -/
def U (X : Type*) : Set (X × Pair → ℝ) := {q | ∀ x, Pos (met q x)}

/-- The size of space at each place is not zero in `U`. Only this is used for the smoothness. -/
theorem det_pos {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) : 0 < (met q x).det := ((pos_iff _).mp (hq x)).2.2

theorem det_cont (x : X) : Continuous fun q : X × Pair → ℝ => (met q x).det := by
  simp only [met, det_sym]
  fun_prop

/-- `U` is open. -/
theorem U_open [Finite X] : IsOpen (U X) := by
  have e : U X = ⋂ x : X, {q | 0 < q (x, pair 0 0)} ∩ ({q | 0 < q (x, pair 0 0) * q (x, pair 1 1) - q (x, pair 0 1) ^ 2} ∩ {q | 0 < (met q x).det}) := by
    ext q
    simp only [U, mem_setOf_eq, mem_iInter, mem_inter_iff, met, pos_iff]
  rw [e]
  exact isOpen_iInter_of_finite fun x => (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (det_cont x)))

/-- The flat metric `δ_ab` at every place. -/
def flat : X × Pair → ℝ := fun i => if i.2.1.1 = i.2.1.2 then 1 else 0

/-- `U` is not empty: it contains the flat metric. -/
theorem flat_mem : (flat : X × Pair → ℝ) ∈ U X := fun x => by
  refine (pos_iff _).mpr ?_
  rw [det_sym]
  simp [flat, pair]

/-! ### Part B. DeWitt's metric at one place -/

/-- The momentum as a symmetric matrix `π^ab`. The number `p (a, b)` with `a < b` is the momentum that belongs to the coordinate `g_ab`. This coordinate stands twice in the matrix of the metric, so `π^ab` is half of it. -/
noncomputable def mom (p : Pair → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => if a = b then p (pair a b) else p (pair a b) / 2

theorem mom_apply (p : Pair → ℝ) (a b : Fin 3) : mom p a b = if a = b then p (pair a b) else p (pair a b) / 2 := rfl

/-- The matrix `π` of one unit of momentum in the coordinate `P`. -/
noncomputable def unit (P : Pair) : Matrix (Fin 3) (Fin 3) ℝ := mom (Pi.single P 1)

theorem mom_sum (p : Pair → ℝ) : mom p = ∑ P, p P • unit P := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, unit, mom_apply, Pi.single_apply, smul_eq_mul]
  by_cases h : a = b
  · simp [h]
  · simp only [h, if_false, ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

/-- **DeWitt's form** of two momenta `π` and `ρ` at a place with the metric `g`: `(1/√g) (tr (π g ρ g) - tr (π g) tr (ρ g) / 2)`. -/
noncomputable def form (g π ρ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (√g.det)⁻¹ * ((π * g * ρ * g).trace - (π * g).trace * (ρ * g).trace / 2)

theorem form_comm (g π ρ : Matrix (Fin 3) (Fin 3) ℝ) : form g π ρ = form g ρ π := by
  unfold form
  rw [Matrix.mul_assoc (π * g), Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_comm (π * g).trace]

theorem form_sum_left {κ : Type*} [Fintype κ] (g ρ : Matrix (Fin 3) (Fin 3) ℝ) (c : κ → ℝ) (M : κ → Matrix (Fin 3) (Fin 3) ℝ) : form g (∑ k, c k • M k) ρ = ∑ k, c k * form g (M k) ρ := by
  unfold form
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **DeWitt's metric at one place**: the symmetric matrix of six rows and six columns that belongs to the six coordinates `g_ab`, `a ≤ b`. -/
noncomputable def six (g : Matrix (Fin 3) (Fin 3) ℝ) (P P' : Pair) : ℝ := form g (unit P) (unit P')

/-- DeWitt's metric is even. -/
theorem six_even (g : Matrix (Fin 3) (Fin 3) ℝ) (P P' : Pair) : six g P P' = six g P' P := form_comm g _ _

/-- One row of DeWitt's metric, with the momenta in the columns. -/
theorem six_row (g : Matrix (Fin 3) (Fin 3) ℝ) (P : Pair) (p : Pair → ℝ) : ∑ P', six g P P' * p P' = form g (unit P) (mom p) := by
  rw [form_comm, mom_sum p, form_sum_left]
  exact Finset.sum_congr rfl fun P' _ => by rw [form_comm, six, mul_comm]

/-- **The quadratic form of DeWitt's metric** in the six momenta is `(1/√g) (tr (π g π g) - (tr π g)² / 2)`. -/
theorem six_form (g : Matrix (Fin 3) (Fin 3) ℝ) (p p' : Pair → ℝ) : ∑ P, ∑ P', six g P P' * p P * p' P' = form g (mom p) (mom p') := by
  rw [mom_sum p, form_sum_left]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← six_row, Finset.mul_sum]
  exact Finset.sum_congr rfl fun P' _ => by ring

/-- The trace of the matrix of one unit of momentum: one for `g_aa`, zero for `g_ab` with `a < b`. -/
theorem trace_unit (P : Pair) : (unit P).trace = if P.1.1 = P.1.2 then 1 else 0 := by
  obtain ⟨⟨a, b⟩, h⟩ := P
  fin_cases a <;> fin_cases b <;> simp [unit, mom_apply, Matrix.trace, pair, Pi.single_apply]

section
variable [Fintype X]

theorem entry_smooth {m : WithTop ℕ∞} (x : X) (a b : Fin 3) : ContDiff ℝ m fun q : X × Pair → ℝ => met q x a b := contDiff_apply ℝ ℝ (x, pair a b)

theorem det_smooth {m : WithTop ℕ∞} (x : X) : ContDiff ℝ m fun q : X × Pair → ℝ => (met q x).det := by
  simp only [Matrix.det_fin_three, met_apply]
  fun_prop

theorem trace_smooth {m : WithTop ℕ∞} (x : X) (π ρ : Matrix (Fin 3) (Fin 3) ℝ) : ContDiff ℝ m fun q : X × Pair → ℝ => (π * met q x * ρ * met q x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, met_apply]
  fun_prop

theorem trace_one_smooth {m : WithTop ℕ∞} (x : X) (π : Matrix (Fin 3) (Fin 3) ℝ) : ContDiff ℝ m fun q : X × Pair → ℝ => (π * met q x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, met_apply]
  fun_prop

/-- The root of the size of space is smooth in `U`. -/
theorem root_smooth {m : WithTop ℕ∞} (x : X) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => √(met q x).det) (U X) :=
  (det_smooth x).contDiffOn.sqrt fun _ hq => (det_pos hq x).ne'

/-- DeWitt's form is smooth in `U`, to every order. -/
theorem form_smooth {m : WithTop ℕ∞} (x : X) (π ρ : Matrix (Fin 3) (Fin 3) ℝ) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => form (met q x) π ρ) (U X) :=
  ((root_smooth x).inv fun _ hq => (Real.sqrt_pos.mpr (det_pos hq x)).ne').mul ((trace_smooth x π ρ).sub (((trace_one_smooth x π).mul (trace_one_smooth x ρ)).div_const 2)).contDiffOn

/-- **DeWitt's metric is smooth in `U`**, to every order. -/
theorem six_smooth {m : WithTop ℕ∞} (x : X) (P P' : Pair) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => six (met q x) P P') (U X) := form_smooth x _ _

end

/-- DeWitt's form written with the entries, for symmetric `g` and `ρ`: `(1/√g) ∑ (g_ac g_bd + g_ad g_bc - g_ab g_cd) π^ab ρ^cd / 2`. -/
theorem form_index (g π ρ : Matrix (Fin 3) (Fin 3) ℝ) (hg : ∀ a b, g a b = g b a) (hρ : ∀ a b, ρ a b = ρ b a) :
    form g π ρ = (√g.det)⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, (g a c * g b d + g a d * g b c - g a b * g c d) / 2 * π a b * ρ c d := by
  unfold form
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hg 1 0, hg 2 0, hg 2 1, hρ 1 0, hρ 2 0, hρ 2 1]
  ring

/-- The six momenta that belong to a symmetric matrix `π`. -/
noncomputable def back (π : Matrix (Fin 3) (Fin 3) ℝ) : Pair → ℝ := fun P => if P.1.1 = P.1.2 then π P.1.1 P.1.2 else 2 * π P.1.1 P.1.2

theorem mom_back (π : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ a b, π a b = π b a) : mom (back π) = π := by
  ext a b
  rw [mom_apply]
  by_cases e : a = b
  · subst e
    simp [back, pair]
  · rw [if_neg e]
    rcases lt_or_gt_of_ne e with l | l
    · simp [back, pair, min_eq_left l.le, max_eq_right l.le, e]
    · simp [back, pair, min_eq_right l.le, max_eq_left l.le, Ne.symm e, h a b]

/-- **The direction of the size.** For a momentum `π = g⁻¹` DeWitt's form is negative: `-(3/2) / √g`. -/
theorem form_inv {g : Matrix (Fin 3) (Fin 3) ℝ} (h : g.det ≠ 0) : form g g⁻¹ g⁻¹ = -(3 / 2) * (√g.det)⁻¹ := by
  have e : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr h)
  unfold form
  rw [Matrix.mul_assoc (g⁻¹ * g), e, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
  push_cast
  ring

/-- A momentum that changes the shape of space and not its size: `π = g₁₁ e₀₀ - g₀₀ e₁₁`. -/
noncomputable def shape (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => if a = 0 ∧ b = 0 then g 1 1 else if a = 1 ∧ b = 1 then -g 0 0 else 0

/-- **A direction of the shape.** For the momentum `shape g` DeWitt's form is `(1/√g) 2 g₀₀ g₁₁ (g₀₀ g₁₁ - g₀₁²)`, which is positive for a positive metric. -/
theorem form_shape (g : Matrix (Fin 3) (Fin 3) ℝ) (h : g 1 0 = g 0 1) : form g (shape g) (shape g) = (√g.det)⁻¹ * (2 * g 0 0 * g 1 1 * (g 0 0 * g 1 1 - g 0 1 ^ 2)) := by
  unfold form
  congr 1
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, shape, h]
  ring

/-- **DeWitt's metric has both signs** at a positive metric of space: it is negative for the momentum of the size and positive for a momentum of the shape. -/
theorem two_signs {u : Pair → ℝ} (h : Pos (sym u)) : (∃ p : Pair → ℝ, ∑ P, ∑ P', six (sym u) P P' * p P * p P' < 0) ∧ ∃ p : Pair → ℝ, 0 < ∑ P, ∑ P', six (sym u) P P' * p P * p P' := by
  obtain ⟨h₁, h₂, h₃⟩ := (pos_iff u).mp h
  have r : 0 < (√(sym u).det)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr h₃)
  have t : (sym u).transpose = sym u := by
    ext a b
    exact sym_even u b a
  refine ⟨⟨back (sym u)⁻¹, ?_⟩, ⟨back (shape (sym u)), ?_⟩⟩
  · rw [six_form, mom_back _ fun a b => by
      have := congrFun (congrFun (Matrix.transpose_nonsing_inv (sym u)) b) a
      rw [t] at this
      exact this, form_inv h₃.ne']
    linarith
  · rw [six_form, mom_back _ fun a b => by simp only [shape, Matrix.of_apply, and_comm], form_shape _ (sym_even u 1 0)]
    simp only [sym_apply]
    have h₄ : 0 < u (pair 1 1) := by
      by_contra neg
      nlinarith [sq_nonneg (u (pair 0 1)), mul_nonpos_of_nonneg_of_nonpos h₁.le (not_lt.mp neg)]
    positivity

/-! ### Part C. The equation without time of one place -/

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The momentum at the place `x` as a symmetric matrix `π^ab (x)`. -/
noncomputable def momat (p : X × Pair → ℝ) (x : X) : Matrix (Fin 3) (Fin 3) ℝ := mom fun P => p (x, P)

/-- **The potential of the place `x`**: `-√g (R - 2Λ)`. `R` stands for the curvature of space at `x`. Here it is any function of the metrics at all places. `Λ` is the cosmological constant. -/
noncomputable def pot (Λ : ℝ) (R : (X × Pair → ℝ) → ℝ) (x : X) (q : X × Pair → ℝ) : ℝ := -(√(met q x).det * (R q - 2 * Λ))

section
variable [DecidableEq X]

/-- **DeWitt's metric of the place `x`** on the space of all heavy variables. It is `six` for the six variables of the place `x` and zero for the variables of the other places. -/
noncomputable def dewitt (x : X) (q : X × Pair → ℝ) (i j : X × Pair) : ℝ := if i.1 = x ∧ j.1 = x then six (met q x) i.2 j.2 else 0

/-- DeWitt's metric of a place is even. -/
theorem dewitt_even (x : X) (q : X × Pair → ℝ) (i j : X × Pair) : dewitt x q i j = dewitt x q j i := by
  unfold dewitt
  rw [six_even]
  simp only [and_comm]

variable [Fintype X]

/-- DeWitt's metric of a place is smooth in `U`, to every order. -/
theorem dewitt_smooth {m : WithTop ℕ∞} (x : X) (i j : X × Pair) : ContDiffOn ℝ m (fun q => dewitt x q i j) (U X) := by
  unfold dewitt
  split_ifs
  · exact six_smooth x _ _
  · exact contDiffOn_const

/-- One row of DeWitt's metric of the place `x`. -/
theorem dewitt_row (x : X) (q p : X × Pair → ℝ) (i : X × Pair) : ∑ j, dewitt x q i j * p j = if i.1 = x then form (met q x) (unit i.2) (momat p x) else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => Finset.sum_eq_zero fun P' _ => by rw [dewitt, if_neg fun h => hy h.2, zero_mul]]
  split_ifs with h
  · rw [momat, ← six_row]
    exact Finset.sum_congr rfl fun P' _ => by rw [dewitt, if_pos ⟨h, rfl⟩]
  · exact Finset.sum_eq_zero fun P' _ => by rw [dewitt, if_neg fun h' => h h'.1, zero_mul]

/-- The quadratic form of DeWitt's metric of the place `x` in all momenta: only the momenta at `x` count. -/
theorem dewitt_sum (x : X) (q p : X × Pair → ℝ) : ∑ i, ∑ j, dewitt x q i j * p i * p j = form (met q x) (momat p x) (momat p x) := by
  have e : ∀ i, ∑ j, dewitt x q i j * p i * p j = p i * ∑ j, dewitt x q i j * p j := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e, dewitt_row]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => Finset.sum_eq_zero fun P _ => by rw [if_neg hy, mul_zero]]
  simp only [if_true]
  rw [momat, mom_sum fun P => p (x, P), form_sum_left]

/-- **The equation of one place is of the kind that `Strongweak` and `Anytime` are about.** The metric on the heavy variables is DeWitt's metric of the place `x`, and the potential is `-√g (R - 2Λ)`. The curvature term `R`, the shift `b`, the terms `a`, `r`, `d` of the order of the factors and the energy `h` of the content are any functions that are smooth in `U`. The lapse is one. -/
theorem place_fine (x : X) {n : ℕ} (Λ : ℝ) {R : (X × Pair → ℝ) → ℝ} {b a : (X × Pair → ℝ) → X × Pair → ℝ} {r d : (X × Pair → ℝ) → ℝ} {h : (X × Pair → ℝ) → W →L[ℂ] W}
    (hR : ContDiffOn ℝ (n + 3 : ℕ) R (U X)) (hb : ∀ i, ContDiffOn ℝ (n + 3 : ℕ) (fun q => b q i) (U X)) (ha : ∀ i, ContDiffOn ℝ (n + 2 : ℕ) (fun q => a q i) (U X))
    (hr : ContDiffOn ℝ (n + 1 : ℕ) r (U X)) (hd : ContDiffOn ℝ (n + 1 : ℕ) d (U X)) (hh : ContDiffOn ℝ (n + 1 : ℕ) h (U X)) :
    Fine (U X) n (dewitt x) b a r d (pot Λ R x) h where
  metric i j := dewitt_smooth x i j
  even q _ i j := dewitt_even x q i j
  shift := hb
  single := ha
  rest := hr
  loss := hd
  V := ((root_smooth x).mul (hR.sub contDiffOn_const)).neg
  energy := hh

/-- Hamilton's function of one place, with DeWitt's form not written out. -/
theorem place_form (x : X) (Λ : ℝ) (R : (X × Pair → ℝ) → ℝ) (b a : (X × Pair → ℝ) → X × Pair → ℝ) (r d : (X × Pair → ℝ) → ℝ) (h : (X × Pair → ℝ) → W →L[ℂ] W) (p q : X × Pair → ℝ) :
    ham (weak (dewitt x) b a r d (pot Λ R x) h) p q = form (met q x) (momat p x) (momat p x) - √(met q x).det * (R q - 2 * Λ) + 2 * ∑ i, b q i * p i := by
  simp only [ham, weak, pot]
  rw [dewitt_sum]
  ring

/-- **Hamilton's function of one place is that of Arnowitt, Deser and Misner**, with the lapse one:

`(1/√g) (tr (π g π g) - (tr π g)² / 2) - √g (R - 2Λ) + 2 ∑ b p`.

`g` is the metric of space at `x` and `π` the momentum at `x`. The first term is `(1/√g) (π^ab π_ab - π² / 2)`. -/
theorem place_ham (x : X) (Λ : ℝ) (R : (X × Pair → ℝ) → ℝ) (b a : (X × Pair → ℝ) → X × Pair → ℝ) (r d : (X × Pair → ℝ) → ℝ) (h : (X × Pair → ℝ) → W →L[ℂ] W) (p q : X × Pair → ℝ) :
    ham (weak (dewitt x) b a r d (pot Λ R x) h) p q
      = (√(met q x).det)⁻¹ * ((momat p x * met q x * momat p x * met q x).trace - (momat p x * met q x).trace ^ 2 / 2) - √(met q x).det * (R q - 2 * Λ) + 2 * ∑ i, b q i * p i := by
  rw [place_form]
  unfold form
  ring

/-- **The speed of the metric** in a history of the equation of the place `x`: the metric at `x` moves with DeWitt's form of its own momentum and with the shift, and the metric at other places moves only with the shift. -/
theorem place_speed (x : X) (Λ : ℝ) (R : (X × Pair → ℝ) → ℝ) (b a : (X × Pair → ℝ) → X × Pair → ℝ) (r d : (X × Pair → ℝ) → ℝ) (h : (X × Pair → ℝ) → W →L[ℂ] W) (p q : X × Pair → ℝ) (i : X × Pair) :
    speed (weak (dewitt x) b a r d (pot Λ R x) h) p q i = (if i.1 = x then form (met q x) (unit i.2) (momat p x) else 0) + b q i := by
  simp only [speed, weak]
  rw [dewitt_row]

end

/-! ### The equations with one slope -/

section
variable {ι : Type*} [Fintype ι]

/-- **An equation of the kind of the momentum constraint is also of the kind of `Strongweak`.** It has no term with two slopes and no potential. `β` stands before the single slopes, `δ` belongs to the order of the factors and `μ` is the momentum of the content. In relativity there are three such equations for each place, and the factor that one multiplies each with is a part of the shift of Arnowitt, Deser and Misner. -/
theorem push_fine {S : Set (ι → ℝ)} {n : ℕ} {β : (ι → ℝ) → ι → ℝ} {δ : (ι → ℝ) → ℝ} {μ : (ι → ℝ) → W →L[ℂ] W}
    (hβ : ∀ i, ContDiffOn ℝ (n + 3 : ℕ) (fun q => β q i) S) (hδ : ContDiffOn ℝ (n + 1 : ℕ) δ S) (hμ : ContDiffOn ℝ (n + 1 : ℕ) μ S) :
    Fine S n (fun _ _ _ => 0) β (fun _ _ => 0) (fun _ => 0) δ (fun _ => 0) μ where
  metric _ _ := contDiffOn_const
  even _ _ _ _ := rfl
  shift := hβ
  single _ := contDiffOn_const
  rest := contDiffOn_const
  loss := hδ
  V := contDiffOn_const
  energy := hμ

/-- Hamilton's function of an equation with one slope is linear in the momenta: `2 ∑ β p`. -/
theorem push_ham [DecidableEq ι] (β : (ι → ℝ) → ι → ℝ) (δ : (ι → ℝ) → ℝ) (μ : (ι → ℝ) → W →L[ℂ] W) (p q : ι → ℝ) :
    ham (weak (fun _ _ _ => 0) β (fun _ _ => 0) (fun _ => 0) δ (fun _ => 0) μ) p q = 2 * ∑ i, β q i * p i := by
  simp [ham, weak]

/-- The speed of the heavy variables in a history of an equation with one slope is `β`. -/
theorem push_speed [DecidableEq ι] (β : (ι → ℝ) → ι → ℝ) (δ : (ι → ℝ) → ℝ) (μ : (ι → ℝ) → W →L[ℂ] W) (p q : ι → ℝ) (i : ι) :
    speed (weak (fun _ _ _ => 0) β (fun _ _ => 0) (fun _ => 0) δ (fun _ => 0) μ) p q i = β q i := by
  simp [speed, weak]

end

/-! ### Part D. Smooth laws for all places -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CompleteSpace W]

/-- `Strongweak.strong_whole` with Hamilton's function and the speed, and for every state that is the same in `k`. The coefficients are smooth in the open set `S`, and `k` is a compact part of `S`. There is a law that is smooth everywhere and has in `k` the Hamilton function, the speed and the energy of the usual equation. Every state that is in `k` the same as a solution of the usual equation in `S` obeys this law in `k`. -/
theorem fine_whole {S k : Set (ι → ℝ)} (So : IsOpen S) (kc : IsCompact k) (kS : k ⊆ S) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (s : Fine S n G b a r d V h) :
    ∃ L : Law ι W, L.Smooth n ∧ (∀ q ∈ k, ∀ p, ham L p q = ham (weak G b a r d V h) p q) ∧ (∀ q ∈ k, ∀ p i, speed L p q i = speed (weak G b a r d V h) p q i) ∧ (∀ q ∈ k, L.energy q = h q)
      ∧ ((∀ q ∈ S, ∀ u v, ⟪h q u, v⟫_ℂ = ⟪u, h q v⟫_ℂ) → ∀ q u v, ⟪L.energy q u, v⟫_ℂ = ⟪u, L.energy q v⟫_ℂ)
      ∧ ∀ K Ψ Ψ₁ Ψ₂, Solves S K G b a r d V h Ψ Ψ₁ Ψ₂ → ∀ Ψ' : (ι → ℝ) → W, (∀ q ∈ k, Ψ' q = Ψ q) → Obeys L K k Ψ' := by
  obtain ⟨L, smooth, same, self, state⟩ := strong_whole So kc kS s
  refine ⟨L, smooth, fun q hq p => ?_, fun q hq p i => ?_, fun q hq => (same q hq).2.2.2.2.2.2, self, fun K Ψ Ψ₁ Ψ₂ so Ψ' e => ?_⟩
  · simp only [ham, (same q hq).1, (same q hq).2.1, (same q hq).2.2.1, weak]
  · simp only [speed, (same q hq).1, (same q hq).2.1, weak]
  · obtain ⟨Ψ'', -, e', o⟩ := state K Ψ Ψ₁ Ψ₂ so
    exact (obeys_same (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun q hq => (e' q hq).trans (e q hq).symm) K).mp o

omit [DecidableEq ι] [CompleteSpace W] in
/-- A state that is continuous in the open set `S` is in a compact part `k` of `S` the same as a state that is continuous everywhere. -/
theorem common {S k : Set (ι → ℝ)} (So : IsOpen S) (kc : IsCompact k) (kS : k ⊆ S) {Ψ : (ι → ℝ) → W} (cΨ : ContinuousOn Ψ S) : ∃ Ψ' : (ι → ℝ) → W, Continuous Ψ' ∧ ∀ q ∈ k, Ψ' q = Ψ q := by
  obtain ⟨Ψ', c, e⟩ := extend So kc kS (m := 0) (contDiffOn_zero.mpr cΨ)
  exact ⟨Ψ', contDiff_zero.mp c, e⟩

end

/-- **Smooth laws for all places, with the Hamilton functions of Arnowitt, Deser and Misner.** `k` is a compact set of metrics that are positive at every place. The curvature terms `R x`, the shifts `b x`, the terms `a x`, `r x`, `d x` of the order of the factors and the energies `h x` of the content are smooth in `U`. Then there is for each place `x` a law `C x` that is smooth everywhere. In `k` its Hamilton function is `(1/√g) (tr (π g π g) - (tr π g)² / 2) - √g (R - 2Λ) + 2 ∑ b p` with the metric and the momentum at `x`, and its energy is `h x`. A state that solves the usual equation of every place in `U` is in `k` the same as one continuous state that obeys every `C x` in `k`. -/
theorem gravity_laws [Fintype X] [DecidableEq X] [CompleteSpace W] {k : Set (X × Pair → ℝ)} (kc : IsCompact k) (kU : k ⊆ U X) {n : ℕ} (Λ : ℝ) {R : X → (X × Pair → ℝ) → ℝ} {b a : X → (X × Pair → ℝ) → X × Pair → ℝ} {r d : X → (X × Pair → ℝ) → ℝ} {h : X → (X × Pair → ℝ) → W →L[ℂ] W}
    (hR : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (R x) (U X)) (hb : ∀ x i, ContDiffOn ℝ (n + 3 : ℕ) (fun q => b x q i) (U X)) (ha : ∀ x i, ContDiffOn ℝ (n + 2 : ℕ) (fun q => a x q i) (U X))
    (hr : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (r x) (U X)) (hd : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (d x) (U X)) (hh : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (h x) (U X)) :
    ∃ C : X → Law (X × Pair) W, (∀ x, (C x).Smooth n)
      ∧ (∀ x, ∀ q ∈ k, ∀ p, ham (C x) p q = (√(met q x).det)⁻¹ * ((momat p x * met q x * momat p x * met q x).trace - (momat p x * met q x).trace ^ 2 / 2) - √(met q x).det * (R x q - 2 * Λ) + 2 * ∑ i, b x q i * p i)
      ∧ (∀ x, ∀ q ∈ k, (C x).energy q = h x q)
      ∧ ((∀ x, ∀ q ∈ U X, ∀ u v, ⟪h x q u, v⟫_ℂ = ⟪u, h x q v⟫_ℂ) → ∀ x q u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ)
      ∧ ∀ K Ψ Ψ₁ Ψ₂, ContinuousOn Ψ (U X) → (∀ x, Solves (U X) K (dewitt x) (b x) (a x) (r x) (d x) (pot Λ (R x) x) (h x) Ψ Ψ₁ Ψ₂) → ∃ Ψ' : (X × Pair → ℝ) → W, Continuous Ψ' ∧ (∀ q ∈ k, Ψ' q = Ψ q) ∧ ∀ x, Obeys (C x) K k Ψ' := by
  choose C smooth hamC _ energy self state using fun x => fine_whole U_open kc kU (place_fine (W := W) x Λ (hR x) (hb x) (ha x) (hr x) (hd x) (hh x))
  refine ⟨C, smooth, fun x q hq p => by rw [hamC x q hq, place_ham], energy, fun s x => self x (s x), fun K Ψ Ψ₁ Ψ₂ cΨ so => ?_⟩
  obtain ⟨Ψ', c, e⟩ := common U_open kc kU cΨ
  exact ⟨Ψ', c, e, fun x => state x K Ψ Ψ₁ Ψ₂ (so x) Ψ' e⟩

/-! ### Part E. A check of the constants: Friedmann's universe -/

/-- The root of the size of space for the metric `a² δ_ab` is `a³`. -/
theorem root_round {a : ℝ} (a0 : 0 < a) : √(a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = a ^ 3 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, show (a ^ 2) ^ 3 = (a ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg a0.le 3)]

/-- DeWitt's form at the metric `a² δ_ab` with the momentum `ϖ δ^ab` in one place. -/
theorem form_round {a : ℝ} (a0 : 0 < a) (ϖ : ℝ) (π : Matrix (Fin 3) (Fin 3) ℝ) : form (a ^ 2 • 1) π (ϖ • 1) = -(ϖ * a * π.trace / 2) := by
  unfold form
  rw [root_round a0]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
  push_cast
  field_simp
  ring

section
variable [Fintype X] [DecidableEq X]

/-- **Hamilton's function of Friedmann's universe.** At a place where the metric is `a² δ_ab` and the momentum is `π^ab = (pa / 6a) δ^ab`, Hamilton's function is `-pa² / (24 a) - a³ (R - 2Λ)` and the shift. `pa` is the momentum that belongs to `a`. -/
theorem friedmann_ham (x : X) (Λ : ℝ) (R : (X × Pair → ℝ) → ℝ) (b α : (X × Pair → ℝ) → X × Pair → ℝ) (r d : (X × Pair → ℝ) → ℝ) (h : (X × Pair → ℝ) → W →L[ℂ] W) {p q : X × Pair → ℝ} {a pa : ℝ} (a0 : 0 < a)
    (hg : met q x = a ^ 2 • 1) (hp : momat p x = (pa / (6 * a)) • 1) :
    ham (weak (dewitt x) b α r d (pot Λ R x) h) p q = -(pa ^ 2 / (24 * a)) - a ^ 3 * (R q - 2 * Λ) + 2 * ∑ i, b q i * p i := by
  rw [place_form, hg, hp, form_round a0, root_round a0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The speed of the metric in Friedmann's universe.** With the metric `a² δ_ab` and the momentum `π^ab = (pa / 6a) δ^ab` at the place `x`, the numbers `g_aa` move with `-pa / 12` and the numbers `g_ab`, `a < b`, do not move, apart from the shift. -/
theorem friedmann_speed (x : X) (Λ : ℝ) (R : (X × Pair → ℝ) → ℝ) (b α : (X × Pair → ℝ) → X × Pair → ℝ) (r d : (X × Pair → ℝ) → ℝ) (h : (X × Pair → ℝ) → W →L[ℂ] W) {p q : X × Pair → ℝ} {a pa : ℝ} (a0 : 0 < a)
    (hg : met q x = a ^ 2 • 1) (hp : momat p x = (pa / (6 * a)) • 1) (P : Pair) :
    speed (weak (dewitt x) b α r d (pot Λ R x) h) p q (x, P) = (if P.1.1 = P.1.2 then -(pa / 12) else 0) + b q (x, P) := by
  rw [place_speed, if_pos rfl, hg, hp, form_round a0, trace_unit]
  split_ifs
  · field_simp
    ring
  · simp

end

/-- **Friedmann's equation.** Let `a²` move with `-pa / 12` (`friedmann_speed`), so `2 a a' = -pa / 12`, and let Hamilton's function of the place and the content `a³ ρ` add up to zero (`friedmann_ham`). Then `3 (ȧ / a)² = Λ - R / 2 + ρ / 2` with `ȧ = 2 a'`. In units with `16 π G = 1`, and with `R = 6 k / a²`, this is `3 (ȧ / a)² = Λ - 3 k / a² + 8 π G ρ`. The factor two: a history moves with half of Hamilton's function, so its parameter is twice the proper time at the lapse one. -/
theorem friedmann {a a' pa R Λ ρ : ℝ} (a0 : 0 < a) (rate : 2 * a * a' = -(pa / 12)) (zero : -(pa ^ 2 / (24 * a)) - a ^ 3 * (R - 2 * Λ) + a ^ 3 * ρ = 0) :
    3 * (2 * a' / a) ^ 2 = Λ - R / 2 + ρ / 2 := by
  have e : pa = -(24 * a * a') := by linarith
  rw [e] at zero
  have z : a * (24 * a' ^ 2) = a * (a ^ 2 * (2 * Λ - R + ρ)) := by
    field_simp at zero
    linarith
  have z' := mul_left_cancel₀ a0.ne' z
  field_simp
  linarith

#print axioms sym_apply
#print axioms pair_comm
#print axioms sym_even
#print axioms det_sym
#print axioms quad_sym
#print axioms pos_iff
#print axioms met_apply
#print axioms det_pos
#print axioms det_cont
#print axioms U_open
#print axioms flat_mem
#print axioms mom_apply
#print axioms mom_sum
#print axioms form_comm
#print axioms form_sum_left
#print axioms six_even
#print axioms six_row
#print axioms six_form
#print axioms trace_unit
#print axioms entry_smooth
#print axioms det_smooth
#print axioms trace_smooth
#print axioms trace_one_smooth
#print axioms root_smooth
#print axioms form_smooth
#print axioms six_smooth
#print axioms form_index
#print axioms mom_back
#print axioms form_inv
#print axioms form_shape
#print axioms two_signs
#print axioms dewitt_even
#print axioms dewitt_smooth
#print axioms dewitt_row
#print axioms dewitt_sum
#print axioms place_fine
#print axioms place_form
#print axioms place_ham
#print axioms place_speed
#print axioms push_fine
#print axioms push_ham
#print axioms push_speed
#print axioms fine_whole
#print axioms common
#print axioms gravity_laws
#print axioms root_round
#print axioms form_round
#print axioms friedmann_ham
#print axioms friedmann_speed
#print axioms friedmann
end Placegravity
