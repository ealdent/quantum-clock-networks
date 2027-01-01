import Gravitytime
import Everysize
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/- **States that obey the equation of gravity at every place, if the places do not act on one another.**

`Gravitytime` is about states that obey the equations of general relativity at each of finitely many places. It does not show that there is such a state other than zero. This file shows it for the case in which the curvature term at a place depends only on the metric at this place, and the momentum rules are left out (`β = 0`, `δ = 0`, `P = 0`, which every state satisfies). Gravity is believed to become like this near a singularity (Belinski, Khalatnikov, Lifshitz).

The curvature `R` and the energies of the content at a place are any smooth functions of the determinant of the metric there. The content has finitely many levels at each place.

**What is proved.** `ℓ₁`, `ℓ₂`, `ℓ₃` are the logarithms of the three leading minors `Δ₁`, `Δ₂`, `Δ₃ = det g` of the metric at a place (`logs`).
1. DeWitt's form of the slopes of `ℓₖ` and `ℓₗ` is `c k l / √g` with the constant numbers `c k l = min k l - k l / 2` (`logs_form`), and `∑ G ∂∂ ℓₖ = -(k² / 2) / √g` (`logs_form₂`). So for a state that is a function `Φ` of the logarithms, the terms with two slopes have constant numbers up to `1 / √g` (`logs_two`). The order of the factors is chosen so that the terms with one slope cancel (`order`, `logs_all`). It is the order `(1/ρ) ∑ ∂ᵢ (ρ G i j ∂ⱼ Ψ)` with `ρ = 1 / (Δ₁ Δ₂ √Δ₃)` (`order_is`).
2. The wave `exp (i K (σ₁ ℓ₁ + σ₂ ℓ₂)) u(ℓ₃)` solves the equation of one place if `u` solves a linear equation in one variable (`Radial`). With `u = exp (-i K (σ₁ + 2 σ₂) t / 3) w` this is `w'' + (K² P² + 2 K h) w = 0`, where `P² = σ₁² / 3 + (σ₁ + 2 σ₂)² / 9 + (2/3) eᵗ (2Λ - R)` and `h = exp (t/2) * energy / 3` (`radial_of`). There is a solution for all `σ`, each level, and every start (`one_place`).
3. Products of such waves over the places, added up over the levels and over finitely many choices of `σ` with any amplitudes, obey the equations of all places (`state_obeys`). The amplitudes can entangle the places. So for every `K` that is not zero there are states that obey all equations and are not zero (`there_are`).
4. If each place only expands or only contracts, and the universe does not stop in the chosen range (`P² > 0`, for example if `R ≤ 2Λ` and `σ` is not zero, `free_if`), the state differs from a quick wave `exp (i K phase) carried` by at most `C / K` in the whole range, and it is bounded there by a number that does not depend on `K` (`wave_fits`). The phase and `carried` do not depend on `K`, they are smooth (`phase_smooth`, `carried_smooth`), and `carried` is not zero (`carried_ne`). The momentum of the phase obeys Hamilton's rule at every place (`phase_rule`). Along a curve that moves with Hamilton's speed for this momentum and any lapse `N`, the phase of each level in `carried` changes with the rate `-∑ N x * energy x` (`carried_ages`): the content at each place gets older by the lapse of its own place.

**What this is worth.** The places do not act on one another. Each equation has slopes only in the variables of its own place, so that the equations agree with each other is easy here. Nothing follows for the curvature of general relativity, which has slopes in space, or for a lattice on which the places act on one another.

**What this does not show.** The momentum rules are left out and not solved. The curvature is not one of a known geometry: the only cases with a clear meaning are zero and functions of the size. The order of the factors depends on the order of the three axes, because the minors do. It is not shown that it is the right one. The states are special: they depend on three of the six numbers of the metric at each place. In `wave_fits` the range has to be closed and bounded in `ℓ₃`, and there is one choice of `σ` and one direction at each place. No values are given for `K₀`, `A` and `B`. That the answer of the state along a history has a small relative error is not stated here; `Ownages` proves it, with histories that are written out. `carried_ages` is about the quick wave and not about the answer `told`. -/
namespace Localgravity
open scoped InnerProductSpace
open Set Function Placegravity Strongweak Movingwave Gravitytime Historywave Anyhistory Anylapse

section
/-! ### Part A. The three minors of the metric at one place -/

/-- The three leading minors of the matrix with the six entries `u`. -/
noncomputable def minor (u : Pair → ℝ) : Fin 3 → ℝ := ![u (pair 0 0), u (pair 0 0) * u (pair 1 1) - u (pair 0 1) ^ 2, (sym u).det]

/-- The slopes of the minors as symmetric matrices. -/
def grad (u : Pair → ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![!![1, 0, 0; 0, 0, 0; 0, 0, 0],
  !![u (pair 1 1), -u (pair 0 1), 0; -u (pair 0 1), u (pair 0 0), 0; 0, 0, 0],
  !![u (pair 1 1) * u (pair 2 2) - u (pair 1 2) ^ 2, u (pair 0 2) * u (pair 1 2) - u (pair 0 1) * u (pair 2 2), u (pair 0 1) * u (pair 1 2) - u (pair 1 1) * u (pair 0 2);
     u (pair 0 2) * u (pair 1 2) - u (pair 0 1) * u (pair 2 2), u (pair 0 0) * u (pair 2 2) - u (pair 0 2) ^ 2, u (pair 0 1) * u (pair 0 2) - u (pair 0 0) * u (pair 1 2);
     u (pair 0 1) * u (pair 1 2) - u (pair 1 1) * u (pair 0 2), u (pair 0 1) * u (pair 0 2) - u (pair 0 0) * u (pair 1 2), u (pair 0 0) * u (pair 1 1) - u (pair 0 1) ^ 2]]

theorem grad_even (u : Pair → ℝ) (k : Fin 3) (a b : Fin 3) : grad u k a b = grad u k b a := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl

/-- The numbers `min i j - i j / 2` for `i, j = 1, 2, 3`. -/
noncomputable def c (k l : Fin 3) : ℝ := min ((k : ℝ) + 1) (l + 1) - (k + 1) * (l + 1) / 2

theorem c_is : c 0 0 = 1 / 2 ∧ c 0 1 = 0 ∧ c 0 2 = -(1 / 2) ∧ c 1 0 = 0 ∧ c 1 1 = 0 ∧ c 1 2 = -1 ∧ c 2 0 = -(1 / 2) ∧ c 2 1 = -1 ∧ c 2 2 = -(3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [c, min_def]

theorem pairs_sum {M : Type*} [AddCommMonoid M] (f : Pair → M) : ∑ P, f P = f (pair 0 0) + f (pair 0 1) + f (pair 0 2) + f (pair 1 1) + f (pair 1 2) + f (pair 2 2) := by
  have : (Finset.univ : Finset Pair) = {pair 0 0, pair 0 1, pair 0 2, pair 1 1, pair 1 2, pair 2 2} := by decide
  rw [this]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- The product of the slope of a minor with the metric. It has zeros below the diagonal. -/
theorem grad_met (u : Pair → ℝ) (k : Fin 3) : grad u k * sym u = ![!![minor u 0, u (pair 0 1), u (pair 0 2); 0, 0, 0; 0, 0, 0],
    !![minor u 1, 0, u (pair 1 1) * u (pair 0 2) - u (pair 0 1) * u (pair 1 2); 0, minor u 1, u (pair 0 0) * u (pair 1 2) - u (pair 0 1) * u (pair 0 2); 0, 0, 0],
    !![minor u 2, 0, 0; 0, minor u 2, 0; 0, 0, minor u 2]] k := by
  have e1 := Placegravity.pair_comm 1 0
  have e2 := Placegravity.pair_comm 2 0
  have e3 := Placegravity.pair_comm 2 1
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [sym_apply]
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [minor, grad, det_sym, e1, e2, e3] <;> ring

/-- **DeWitt's form of the slopes of two minors** is constant up to the minors themselves and the root of the size. -/
theorem form_grad (u : Pair → ℝ) (k l : Fin 3) : form (sym u) (grad u k) (grad u l) = (√(sym u).det)⁻¹ * (c k l * (minor u k * minor u l)) := by
  unfold form
  congr 1
  rw [Matrix.mul_assoc (grad u k * sym u), grad_met, grad_met]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := c_is
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h01, h02, h10, h11, h12, h20, h21, h22] <;> simp <;> ring

/-- How the slope of a minor changes if the metric changes in the direction `v`. -/
def grad₂ (u v : Pair → ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![0,
  !![v (pair 1 1), -v (pair 0 1), 0; -v (pair 0 1), v (pair 0 0), 0; 0, 0, 0],
  !![v (pair 1 1) * u (pair 2 2) + u (pair 1 1) * v (pair 2 2) - 2 * u (pair 1 2) * v (pair 1 2), v (pair 0 2) * u (pair 1 2) + u (pair 0 2) * v (pair 1 2) - v (pair 0 1) * u (pair 2 2) - u (pair 0 1) * v (pair 2 2), v (pair 0 1) * u (pair 1 2) + u (pair 0 1) * v (pair 1 2) - v (pair 1 1) * u (pair 0 2) - u (pair 1 1) * v (pair 0 2);
     v (pair 0 2) * u (pair 1 2) + u (pair 0 2) * v (pair 1 2) - v (pair 0 1) * u (pair 2 2) - u (pair 0 1) * v (pair 2 2), v (pair 0 0) * u (pair 2 2) + u (pair 0 0) * v (pair 2 2) - 2 * u (pair 0 2) * v (pair 0 2), v (pair 0 1) * u (pair 0 2) + u (pair 0 1) * v (pair 0 2) - v (pair 0 0) * u (pair 1 2) - u (pair 0 0) * v (pair 1 2);
     v (pair 0 1) * u (pair 1 2) + u (pair 0 1) * v (pair 1 2) - v (pair 1 1) * u (pair 0 2) - u (pair 1 1) * v (pair 0 2), v (pair 0 1) * u (pair 0 2) + u (pair 0 1) * v (pair 0 2) - v (pair 0 0) * u (pair 1 2) - u (pair 0 0) * v (pair 1 2), v (pair 0 0) * u (pair 1 1) + u (pair 0 0) * v (pair 1 1) - 2 * u (pair 0 1) * v (pair 0 1)]]

theorem grad₂_even (u v : Pair → ℝ) (k : Fin 3) (a b : Fin 3) : grad₂ u v k a b = grad₂ u v k b a := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl

/-- A polynomial of order three in one variable has the expected slope at zero. -/
theorem poly {f : ℝ → ℝ} (A B C E : ℝ) (h : ∀ t, f t = A + t * B + t ^ 2 * C + t ^ 3 * E) : HasDerivAt f B 0 := by
  have : f = fun t => A + t * B + t ^ 2 * C + t ^ 3 * E := funext h
  rw [this]
  have i := hasDerivAt_id (0 : ℝ)
  refine (((((i.mul_const B).const_add A).add ((i.pow 2).mul_const C))).add ((i.pow 3).mul_const E)).congr_deriv ?_
  simp

/-- The six entries of a symmetric matrix as factors: the ones off the diagonal count twice. -/
theorem back_sum (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Pair → ℝ) : ∑ P, back M P * v P = M 0 0 * v (pair 0 0) + 2 * M 0 1 * v (pair 0 1) + 2 * M 0 2 * v (pair 0 2) + M 1 1 * v (pair 1 1) + 2 * M 1 2 * v (pair 1 2) + M 2 2 * v (pair 2 2) := by
  rw [pairs_sum]
  simp [back, pair]

theorem minor_slope (u v : Pair → ℝ) (k : Fin 3) : HasDerivAt (fun t : ℝ => minor (u + t • v) k) (∑ P, back (grad u k) P * v P) 0 := by
  rw [back_sum]
  fin_cases k
  · exact poly (u (pair 0 0)) _ 0 0 fun t => by simp [minor, grad]
  · exact poly (minor u 1) _ (minor v 1) 0 fun t => by
      simp [minor, grad]
      ring
  · refine poly (minor u 2) _ (∑ P, back (grad v 2) P * u P) (minor v 2) fun t => ?_
    rw [back_sum]
    simp [minor, grad, det_sym]
    ring

theorem grad_slope (u v : Pair → ℝ) (k : Fin 3) (a b : Fin 3) : HasDerivAt (fun t : ℝ => grad (u + t • v) k a b) (grad₂ u v k a b) 0 := by
  refine poly (grad u k a b) _ (if k = 2 then grad v k a b else 0) 0 fun t => ?_
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [grad, grad₂] <;> ring

/-- The second slope of a minor. -/
theorem back_slope (u v : Pair → ℝ) (k : Fin 3) (P : Pair) : HasDerivAt (fun t : ℝ => back (grad (u + t • v) k) P) (back (grad₂ u v k) P) 0 := by
  unfold back
  split_ifs
  · exact grad_slope u v k _ _
  · exact (grad_slope u v k _ _).const_mul 2

theorem form_diag (g π ρ : Matrix (Fin 3) (Fin 3) ℝ) : form g π ρ = (√g.det)⁻¹ * (((π * g) * (ρ * g)).trace - (π * g).trace * (ρ * g).trace / 2) := by
  rw [form, Matrix.mul_assoc (π * g)]

theorem unit_entry (P : Pair) (a b : Fin 3) : unit P a b = if pair a b = P then (if a = b then 1 else 1 / 2) else 0 := by
  rw [unit, mom_apply]
  simp only [Pi.single_apply]
  split_ifs <;> simp

/-- `tr (M g N g) - tr (M g) tr (N g) / 2` for symmetric matrices, in the entries. -/
theorem trace_entries (g M N : Matrix (Fin 3) (Fin 3) ℝ) : (M * g * N * g).trace - (M * g).trace * (N * g).trace / 2
    = ∑ a, ∑ b, N a b * ((∑ i, ∑ j, g b i * M i j * g j a) - (∑ i, ∑ j, M i j * g j i) * g b a / 2) := by
  have : (M * g * N * g).trace = ∑ a, ∑ b, N a b * ∑ i, ∑ j, g b i * M i j * g j a := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [this]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- One unit of momentum takes one entry of a symmetric matrix. -/
theorem unit_takes (P : Pair) (N : Fin 3 → Fin 3 → ℝ) (even : ∀ a b, N a b = N b a) : ∑ a, ∑ b, unit P a b * N a b = N P.1.1 P.1.2 := by
  obtain ⟨⟨a, b⟩, h⟩ := P
  have e1 := even 1 0
  have e2 := even 2 0
  have e3 := even 2 1
  simp only [Fin.sum_univ_three, unit_entry]
  fin_cases a <;> fin_cases b <;> simp [pair, e1, e2, e3] at h ⊢ <;> ring

/-- One term of the next sum. -/
noncomputable def piece (g M : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : ℝ := (∑ i, ∑ j, g b i * M i j * g j a) - (∑ i, ∑ j, M i j * g j i) * g b a / 2

theorem piece_even (g M : Matrix (Fin 3) (Fin 3) ℝ) (hg : ∀ a b, g a b = g b a) (hM : ∀ a b, M a b = M b a) (a b : Fin 3) : piece g M a b = piece g M b a := by
  unfold piece
  rw [hg b a]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM j i, hg b j, hg i a]; ring

theorem form_unit (u : Pair → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ a b, M a b = M b a) (P : Pair) : form (sym u) M (unit P) = (√(sym u).det)⁻¹ * piece (sym u) M P.1.1 P.1.2 := by
  rw [form, trace_entries]
  congr 1
  exact unit_takes P _ (piece_even _ _ (sym_even u) hM)

/-- The terms with the second slopes of a minor in DeWitt's form, added up. -/
theorem form_grad₂ (u : Pair → ℝ) (k : Fin 3) : ∑ P, form (sym u) (grad₂ u (Pi.single P 1) k) (unit P) = (√(sym u).det)⁻¹ * ((c k k - ((k : ℝ) + 1) ^ 2 / 2) * minor u k) := by
  simp only [form_unit u _ (grad₂_even u _ k), ← Finset.mul_sum]
  congr 1
  obtain ⟨h00, -, -, -, h11, -, -, -, h22⟩ := c_is
  rw [pairs_sum]
  fin_cases k
  · simp [piece, grad₂, h00]
  · simp [piece, grad₂, h11, minor, Fin.sum_univ_three, sym_apply, pair]
    ring
  · simp [piece, grad₂, h22, minor, det_sym, Fin.sum_univ_three, sym_apply, pair]
    ring
end

section
/-! ### Part B. The logarithms of the minors at all places -/

variable {X : Type*}

/-- The six numbers of the metric at the place `x`. -/
def here (q : X × Pair → ℝ) (x : X) : Pair → ℝ := fun P => q (x, P)

theorem met_here (q : X × Pair → ℝ) (x : X) : met q x = sym (here q x) := rfl

/-- **The logarithms of the three leading minors** of the metric at each place. The third one is the logarithm of the determinant. -/
noncomputable def logs (q : X × Pair → ℝ) (m : X × Fin 3) : ℝ := Real.log (minor (here q m.1) m.2)

theorem minor_pos {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (k : Fin 3) : 0 < minor (here q x) k := by
  obtain ⟨a, b, d⟩ := (pos_iff _).mp (hq x)
  fin_cases k
  exacts [a, b, d]

theorem logs_det (q : X × Pair → ℝ) (x : X) : logs q (x, 2) = Real.log (met q x).det := rfl

section
variable [DecidableEq X]

/-- The slopes of the logarithms. -/
noncomputable def lean (q : X × Pair → ℝ) (m : X × Fin 3) (i : X × Pair) : ℝ := if i.1 = m.1 then back (grad (here q m.1) m.2) i.2 / minor (here q m.1) m.2 else 0

/-- The second slopes of the logarithms. -/
noncomputable def lean₂ (q : X × Pair → ℝ) (m : X × Fin 3) (i j : X × Pair) : ℝ := if i.1 = m.1 ∧ j.1 = m.1 then
  back (grad₂ (here q m.1) (Pi.single j.2 1) m.2) i.2 / minor (here q m.1) m.2 - back (grad (here q m.1) m.2) i.2 * back (grad (here q m.1) m.2) j.2 / minor (here q m.1) m.2 ^ 2 else 0

theorem here_along (q : X × Pair → ℝ) (i : X × Pair) (x : X) (t : ℝ) : here (q + t • along i) x = here q x + t • (if i.1 = x then Pi.single i.2 1 else 0 : Pair → ℝ) := by
  funext P
  obtain ⟨y, P'⟩ := i
  simp only [here, Pi.add_apply, Pi.smul_apply, along, Pi.single_apply, Prod.mk.injEq]
  by_cases h : y = x
  · subst h
    simp [Pi.single_apply]
  · simp [h, Ne.symm h]

theorem one_back (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Pair) : ∑ P', back M P' * (Pi.single P 1 : Pair → ℝ) P' = back M P := by
  simp [Pi.single_apply]

/-- The logarithms have these slopes. -/
theorem logs_slope {q : X × Pair → ℝ} (hq : q ∈ U X) (m : X × Fin 3) (i : X × Pair) : HasDerivAt (fun t : ℝ => logs (q + t • along i) m) (lean q m i) 0 := by
  simp only [logs, here_along, lean]
  split_ifs with h
  · have s := minor_slope (here q m.1) (Pi.single i.2 1) m.2
    rw [one_back] at s
    have := s.log (by simpa using (minor_pos hq m.1 m.2).ne')
    simpa using this
  · simpa using hasDerivAt_const (0 : ℝ) _

theorem lean_slope {q : X × Pair → ℝ} (hq : q ∈ U X) (m : X × Fin 3) (i j : X × Pair) : HasDerivAt (fun t : ℝ => lean (q + t • along j) m i) (lean₂ q m i j) 0 := by
  simp only [lean, lean₂, here_along]
  by_cases h : i.1 = m.1
  · by_cases h' : j.1 = m.1
    · simp only [h, h', if_true, and_self]
      have s := minor_slope (here q m.1) (Pi.single j.2 1) m.2
      rw [one_back] at s
      have n := (minor_pos hq m.1 m.2).ne'
      have := (back_slope (here q m.1) (Pi.single j.2 1) m.2 i.2).div s (by simpa using n)
      refine this.congr_deriv ?_
      simp only [zero_smul, add_zero]
      field_simp
    · simpa [h, h'] using hasDerivAt_const (0 : ℝ) _
  · simpa [h] using hasDerivAt_const (0 : ℝ) _

variable [Fintype X]

theorem here_row (x : X) (q : X × Pair → ℝ) (i : X × Pair) (f : X × Pair → ℝ) : ∑ j, dewitt x q i j * f j = if i.1 = x then ∑ P, six (met q x) i.2 P * f (x, P) else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => Finset.sum_eq_zero fun P' _ => by rw [dewitt, if_neg fun h => hy h.2, zero_mul]]
  split_ifs with h
  · exact Finset.sum_congr rfl fun P' _ => by rw [dewitt, if_pos ⟨h, rfl⟩]
  · exact Finset.sum_eq_zero fun P' _ => by rw [dewitt, if_neg fun h' => h h'.1, zero_mul]

/-- **DeWitt's form of the slopes of the logarithms.** At the place `x` it is `c k l / √g`, and it is zero if one of the logarithms belongs to another place. -/
theorem logs_form {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (m m' : X × Fin 3) :
    ∑ i, ∑ j, dewitt x q i j * (lean q m i * lean q m' j) = if m.1 = x ∧ m'.1 = x then (√(met q x).det)⁻¹ * c m.2 m'.2 else 0 := by
  have e : ∀ i, ∑ j, dewitt x q i j * (lean q m i * lean q m' j) = lean q m i * ∑ j, dewitt x q i j * lean q m' j := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e, here_row]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => Finset.sum_eq_zero fun P _ => by rw [if_neg hy, mul_zero]]
  simp only [if_true]
  by_cases h : m.1 = x
  · by_cases h' : m'.1 = x
    · obtain ⟨y, k⟩ := m
      obtain ⟨y', l⟩ := m'
      subst h
      subst h'
      have n := (minor_pos hq y' k).ne'
      have n' := (minor_pos hq y' l).ne'
      have f := six_form (met q y') (back (grad (here q y') k)) (back (grad (here q y') l))
      rw [mom_back _ (grad_even _ _), mom_back _ (grad_even _ _), met_here, form_grad] at f
      simp only [lean, if_true, and_self, met_here]
      have g : ∑ P, back (grad (here q y') k) P / minor (here q y') k * ∑ P', six (sym (here q y')) P P' * (back (grad (here q y') l) P' / minor (here q y') l)
          = (∑ P, ∑ P', six (sym (here q y')) P P' * back (grad (here q y') k) P * back (grad (here q y') l) P') / (minor (here q y') k * minor (here q y') l) := by
        simp only [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ => by field_simp
      rw [g, f]
      field_simp
    · simp [h', lean, Ne.symm h']
  · simp [h, lean, Ne.symm h]

/-- **The terms with the second slopes of the logarithms.** -/
theorem logs_form₂ {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (m : X × Fin 3) :
    ∑ i, ∑ j, dewitt x q i j * lean₂ q m i j = if m.1 = x then (√(met q x).det)⁻¹ * -(((m.2 : ℝ) + 1) ^ 2 / 2) else 0 := by
  simp only [here_row]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => Finset.sum_eq_zero fun P _ => by rw [if_neg hy]]
  simp only [if_true]
  by_cases h : m.1 = x
  · obtain ⟨y, k⟩ := m
    subst h
    have n := (minor_pos hq y k).ne'
    have f := six_form (met q y) (back (grad (here q y) k)) (back (grad (here q y) k))
    rw [mom_back _ (grad_even _ _), met_here, form_grad] at f
    have f₂ := form_grad₂ (here q y) k
    have g₂ : ∑ P, form (sym (here q y)) (grad₂ (here q y) (Pi.single P 1) k) (unit P) = ∑ P, ∑ P', six (sym (here q y)) P P' * back (grad₂ (here q y) (Pi.single P' 1) k) P := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P' _ => ?_
      rw [form_comm, ← mom_back _ (grad₂_even (here q y) (Pi.single P' 1) k), ← six_row]
      exact Finset.sum_congr rfl fun P _ => by rw [six_even, mom_back _ (grad₂_even _ _ _)]
    rw [g₂] at f₂
    simp only [lean₂, and_self, if_true, met_here]
    have g : ∑ P, ∑ P', six (sym (here q y)) P P' * (back (grad₂ (here q y) (Pi.single P' 1) k) P / minor (here q y) k - back (grad (here q y) k) P * back (grad (here q y) k) P' / minor (here q y) k ^ 2)
        = (∑ P, ∑ P', six (sym (here q y)) P P' * back (grad₂ (here q y) (Pi.single P' 1) k) P) / minor (here q y) k - (∑ P, ∑ P', six (sym (here q y)) P P' * back (grad (here q y) k) P * back (grad (here q y) k) P') / minor (here q y) k ^ 2 := by
      simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ => by ring
    rw [g, f, f₂]
    field_simp
    ring
  · simp [h, lean₂, Ne.symm h]
end
end

section
variable {X : Type*} [Fintype X]

theorem minor_smooth {m : WithTop ℕ∞} (x : X) (k : Fin 3) : ContDiff ℝ m fun q : X × Pair → ℝ => minor (here q x) k := by
  fin_cases k
  · exact contDiff_apply ℝ ℝ (x, pair 0 0)
  · show ContDiff ℝ m fun q : X × Pair → ℝ => q (x, pair 0 0) * q (x, pair 1 1) - q (x, pair 0 1) ^ 2
    fun_prop
  · exact det_smooth x

theorem grad_smooth {m : WithTop ℕ∞} (x : X) (k : Fin 3) (P : Pair) : ContDiff ℝ m fun q : X × Pair → ℝ => back (grad (here q x) k) P := by
  have : ∀ a b, ContDiff ℝ m fun q : X × Pair → ℝ => grad (here q x) k a b := fun a b => by
    fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [grad, here] <;> fun_prop
  unfold back
  split_ifs
  exacts [this _ _, contDiff_const.mul (this _ _)]

theorem grad₂_smooth {m : WithTop ℕ∞} (x : X) (k : Fin 3) (v P : Pair) : ContDiff ℝ m fun q : X × Pair → ℝ => back (grad₂ (here q x) (Pi.single v 1) k) P := by
  have : ∀ a b, ContDiff ℝ m fun q : X × Pair → ℝ => grad₂ (here q x) (Pi.single v 1) k a b := fun a b => by
    fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [grad₂, here] <;> fun_prop
  unfold back
  split_ifs
  exacts [this _ _, contDiff_const.mul (this _ _)]

/-- The logarithms are smooth where space has a positive metric. -/
theorem logs_smooth {m : WithTop ℕ∞} (k : X × Fin 3) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => logs q k) (U X) :=
  (minor_smooth k.1 k.2).contDiffOn.log fun _ hq => (minor_pos hq k.1 k.2).ne'

section
variable [DecidableEq X]

theorem lean_smooth {m : WithTop ℕ∞} (k : X × Fin 3) (i : X × Pair) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => lean q k i) (U X) := by
  unfold lean
  split_ifs
  · exact (grad_smooth k.1 k.2 i.2).contDiffOn.div (minor_smooth k.1 k.2).contDiffOn fun _ hq => (minor_pos hq k.1 k.2).ne'
  · exact contDiffOn_const

theorem lean₂_smooth {m : WithTop ℕ∞} (k : X × Fin 3) (i j : X × Pair) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => lean₂ q k i j) (U X) := by
  unfold lean₂
  split_ifs
  · exact ((grad₂_smooth k.1 k.2 j.2 i.2).contDiffOn.div (minor_smooth k.1 k.2).contDiffOn fun _ hq => (minor_pos hq k.1 k.2).ne').sub
      (((grad_smooth k.1 k.2 i.2).mul (grad_smooth k.1 k.2 j.2)).contDiffOn.div ((minor_smooth k.1 k.2).pow 2).contDiffOn fun _ hq => pow_ne_zero 2 (minor_pos hq k.1 k.2).ne')
  · exact contDiffOn_const

/-- **The chosen order of the factors**: the factor of the single slopes at the place `x`. With it the terms with one slope of the logarithms cancel. -/
noncomputable def order (x : X) (q : X × Pair → ℝ) (i : X × Pair) : ℝ := -∑ j, dewitt x q i j * (lean q (x, 0) j + lean q (x, 1) j + 2 * lean q (x, 2) j)

theorem order_smooth {m : WithTop ℕ∞} (x : X) (i : X × Pair) : ContDiffOn ℝ m (fun q => order x q i) (U X) :=
  (ContDiffOn.sum fun j _ => (dewitt_smooth x i j).mul (((lean_smooth _ j).add (lean_smooth _ j)).add (contDiffOn_const.mul (lean_smooth _ j)))).neg

/-- The single slopes of the logarithms with the chosen factors. -/
theorem order_logs {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (m : X × Fin 3) : ∑ i, order x q i * lean q m i = if m.1 = x then (√(met q x).det)⁻¹ * (((m.2 : ℝ) + 1) ^ 2 / 2) else 0 := by
  have e : ∑ i, order x q i * lean q m i = -(∑ i, ∑ j, dewitt x q i j * (lean q m i * lean q (x, 0) j) + ∑ i, ∑ j, dewitt x q i j * (lean q m i * lean q (x, 1) j) + 2 * ∑ i, ∑ j, dewitt x q i j * (lean q m i * lean q (x, 2) j)) := by
    simp only [order, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, neg_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, logs_form hq, logs_form hq, logs_form hq]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := c_is
  obtain ⟨y, k⟩ := m
  by_cases h : y = x
  · simp only [h, and_self, if_true]
    fin_cases k <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22] <;> ring
  · simp [h]
end

/-! ### The chain rule -/

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The slope of a function of several variables along one of them. -/
noncomputable def part (Φ : (κ → ℝ) → W) (m : κ) (y : κ → ℝ) : W := fderiv ℝ Φ y (along m)

omit [Fintype X] in
theorem part_smooth {Φ : (κ → ℝ) → W} {n : ℕ} (s : ContDiff ℝ (n + 1 : ℕ) Φ) (m : κ) : ContDiff ℝ n (part Φ m) :=
  (s.fderiv_right (by norm_cast)).clm_apply contDiff_const

omit [Fintype X] [DecidableEq κ] in
theorem slope_all_parts {g : ℝ → κ → ℝ} {g' : κ → ℝ} {t : ℝ} (d : ∀ m, HasDerivAt (fun t => g t m) (g' m) t) : HasDerivAt g g' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_pi'' fun m => ((d m).hasFDerivAt).congr_fderiv ?_
  ext
  simp

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
/-- The chain rule for one direction. -/
theorem chain {Φ : (κ → ℝ) → W} (s : Differentiable ℝ Φ) {f : κ → (ι → ℝ) → ℝ} {f₁ : κ → ℝ} {e q : ι → ℝ} (d : ∀ m, HasDerivAt (fun t : ℝ => f m (q + t • e)) (f₁ m) 0) :
    HasDerivAt (fun t : ℝ => Φ fun m => f m (q + t • e)) (∑ m, f₁ m • part Φ m fun m => f m q) 0 := by
  have h := HasFDerivAt.comp_hasDerivAt (f := fun (t : ℝ) m => f m (q + t • e)) (0 : ℝ) (s fun m => f m (q + (0 : ℝ) • e)).hasFDerivAt (slope_all_parts d)
  refine h.congr_deriv ?_
  have v : f₁ = ∑ m, f₁ m • along m := by
    funext k
    simp [along, Pi.single_apply]
  conv_lhs => rw [v]
  simp only [map_sum, map_smul, part, zero_smul, add_zero]
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The slopes of a state that is a function `Φ` of the logarithms. -/
noncomputable def along₁ (Φ : (X × Fin 3 → ℝ) → W) (i : X × Pair) (q : X × Pair → ℝ) : W := ∑ m, lean q m i • part Φ m (logs q)

/-- The second slopes of such a state. -/
noncomputable def along₂ (Φ : (X × Fin 3 → ℝ) → W) (i j : X × Pair) (q : X × Pair → ℝ) : W :=
  ∑ m, (lean q m i • ∑ m', lean q m' j • part (part Φ m) m' (logs q) + lean₂ q m i j • part Φ m (logs q))

theorem state_slope {Φ : (X × Fin 3 → ℝ) → W} (s : ContDiff ℝ 2 Φ) (i : X × Pair) : SlopeOn (U X) (along i) (fun q => Φ (logs q)) (along₁ Φ i) := fun q hq =>
  chain (s.differentiable (by norm_num)) (f := fun m q => logs q m) fun m => logs_slope hq m i

theorem state_slope₂ {Φ : (X × Fin 3 → ℝ) → W} (s : ContDiff ℝ 2 Φ) (i j : X × Pair) : SlopeOn (U X) (along j) (along₁ Φ i) (along₂ Φ i j) := fun q hq => by
  refine HasDerivAt.fun_sum fun m _ => ?_
  have := (lean_slope hq m i j).smul (chain ((part_smooth (n := 1) s m).differentiable (by norm_num)) (f := fun m q => logs q m) fun m => logs_slope hq m j)
  simp only [zero_smul, add_zero] at this
  exact this

omit [DecidableEq X] in
theorem logs_cont : ContinuousOn (fun q : X × Pair → ℝ => logs q) (U X) := continuousOn_pi.mpr fun m => (logs_smooth (m := 0) m).continuousOn

theorem along₁_cont {Φ : (X × Fin 3 → ℝ) → W} (s : ContDiff ℝ 2 Φ) (i : X × Pair) : ContinuousOn (along₁ Φ i) (U X) :=
  continuousOn_finset_sum _ fun m _ => (lean_smooth (m := 0) m i).continuousOn.smul ((part_smooth (n := 1) s m).continuous.comp_continuousOn logs_cont)

theorem along₂_cont {Φ : (X × Fin 3 → ℝ) → W} (s : ContDiff ℝ 2 Φ) (i j : X × Pair) : ContinuousOn (along₂ Φ i j) (U X) :=
  continuousOn_finset_sum _ fun m _ => ((lean_smooth (m := 0) m i).continuousOn.smul (continuousOn_finset_sum _ fun m' _ => (lean_smooth (m := 0) m' j).continuousOn.smul
    ((part_smooth (n := 0) (part_smooth (n := 1) s m) m').continuous.comp_continuousOn logs_cont))).add ((lean₂_smooth (m := 0) m i j).continuousOn.smul ((part_smooth (n := 1) s m).continuous.comp_continuousOn logs_cont))

omit [NormedSpace ℝ W] in
/-- A sum over the logarithms of all places in which only the place `x` counts. -/
theorem only_here (x : X) (f : Fin 3 → W) : ∑ m : X × Fin 3, (if m.1 = x then f m.2 else 0) = ∑ k, f k := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x fun y hy => by simp [hy]]
  simp

omit [NormedSpace ℝ W] [Fintype X] [DecidableEq X] in
theorem to_front {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → W) : ∑ i, ∑ j, ∑ m, f i j m = ∑ m, ∑ i, ∑ j, f i j m :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- **DeWitt's metric in the logarithms.** Let the state be a function `Φ` of the logarithms of the minors. Then the terms of the equation of the place `x` with two slopes are, up to `1 / √g`, the terms `∑ c k l ∂ₖ∂ₗ Φ` with constant numbers `c`, and terms with one slope and constant numbers. -/
theorem logs_two {Φ : (X × Fin 3 → ℝ) → W} {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) :
    ∑ i, ∑ j, dewitt x q i j • along₂ Φ i j q = (√(met q x).det)⁻¹ • (∑ k, ∑ l, c k l • part (part Φ (x, k)) (x, l) (logs q) - ∑ k : Fin 3, (((k : ℝ) + 1) ^ 2 / 2) • part Φ (x, k) (logs q)) := by
  have a : ∑ i, ∑ j, dewitt x q i j • along₂ Φ i j q = ∑ m, (∑ m', (∑ i, ∑ j, dewitt x q i j * (lean q m i * lean q m' j)) • part (part Φ m) m' (logs q) + (∑ i, ∑ j, dewitt x q i j * lean₂ q m i j) • part Φ m (logs q)) := by
    simp only [along₂, Finset.smul_sum, smul_add, Finset.sum_smul, smul_smul, Finset.sum_add_distrib]
    exact congrArg₂ _ ((to_front _).trans (Finset.sum_congr rfl fun m _ => to_front _)) (to_front _)
  rw [a]
  simp only [logs_form hq, logs_form₂ hq]
  have b : ∀ m : X × Fin 3, (∑ m' : X × Fin 3, (if m.1 = x ∧ m'.1 = x then (√(met q x).det)⁻¹ * c m.2 m'.2 else 0) • part (part Φ m) m' (logs q) + (if m.1 = x then (√(met q x).det)⁻¹ * -(((m.2 : ℝ) + 1) ^ 2 / 2) else 0) • part Φ m (logs q))
      = if m.1 = x then (√(met q x).det)⁻¹ • (∑ l, c m.2 l • part (part Φ (x, m.2)) (x, l) (logs q) - (((m.2 : ℝ) + 1) ^ 2 / 2) • part Φ (x, m.2) (logs q)) else 0 := by
    rintro ⟨y, k⟩
    by_cases h : y = x
    · subst h
      have := only_here y fun l => ((√(met q y).det)⁻¹ * c k l) • part (part Φ (y, k)) (y, l) (logs q)
      simp only [true_and, if_true]
      rw [smul_sub, Finset.smul_sum]
      simp only [smul_smul]
      rw [← this, mul_neg, neg_smul, ← sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun m' _ => ?_
      obtain ⟨y', l⟩ := m'
      by_cases h' : y' = y
      · subst h'; simp
      · simp [h']
    · simp [h]
  rw [Finset.sum_congr rfl fun m _ => b m, only_here x fun k => (√(met q x).det)⁻¹ • (∑ l, c k l • part (part Φ (x, k)) (x, l) (logs q) - (((k : ℝ) + 1) ^ 2 / 2) • part Φ (x, k) (logs q)), ← Finset.smul_sum, Finset.sum_sub_distrib]

/-- The terms with one slope, with the chosen order of the factors. -/
theorem logs_one {Φ : (X × Fin 3 → ℝ) → W} {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) :
    ∑ i, order x q i • along₁ Φ i q = (√(met q x).det)⁻¹ • ∑ k : Fin 3, (((k : ℝ) + 1) ^ 2 / 2) • part Φ (x, k) (logs q) := by
  have a : ∑ i, order x q i • along₁ Φ i q = ∑ m, (∑ i, order x q i * lean q m i) • part Φ m (logs q) := by
    simp only [along₁, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  rw [a, Finset.smul_sum, ← only_here x]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [order_logs hq]
  obtain ⟨y, k⟩ := m
  by_cases h : y = x
  · subst h; simp [smul_smul]
  · simp [h]

/-- **The equation of a place in the logarithms.** With the chosen order of the factors only the terms `∑ c k l ∂ₖ∂ₗ Φ` are left. -/
theorem logs_all {Φ : (X × Fin 3 → ℝ) → W} {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) :
    ∑ i, ∑ j, dewitt x q i j • along₂ Φ i j q + ∑ i, order x q i • along₁ Φ i q = (√(met q x).det)⁻¹ • ∑ k, ∑ l, c k l • part (part Φ (x, k)) (x, l) (logs q) := by
  rw [logs_two hq, logs_one hq, ← smul_add, sub_add_cancel]
end

section
/-! ### Part C. The equations of gravity without action between the places -/

variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **The content**: one piece at each place. A state of it has an amplitude for every choice `b` of a level at each place. -/
abbrev Content (S : X → Type*) [∀ x, Fintype (S x)] := EuclideanSpace ℂ (∀ x, S x)

/-- The state of the content in which each place `x` is in the level `b x`. -/
noncomputable def pure (b : ∀ x, S x) : Content S := EuclideanSpace.single b 1

/-- The energy that has the value `f b` if each place `x` is in the level `b x`. -/
noncomputable def levels (f : (∀ x, S x) → ℝ) : Content S →L[ℂ] Content S := ∑ b, f b • (EuclideanSpace.proj b : Content S →L[ℂ] ℂ).smulRight (pure b)

theorem levels_pure (f : (∀ x, S x) → ℝ) (b : ∀ x, S x) : levels f (pure b) = f b • pure b := by
  rw [levels, ContinuousLinearMap.sum_apply, Finset.sum_eq_single b (fun b' _ h => ?_) fun h => absurd (Finset.mem_univ b) h]
  · simp [pure]
  · simp [pure, h]

omit [∀ x, DecidableEq (S x)] in
theorem eval_sum {β : Type*} (s : Finset β) (v : β → Content S) (b : ∀ x, S x) : (∑ i ∈ s, v i) b = ∑ i ∈ s, v i b :=
  map_sum (EuclideanSpace.proj b : Content S →L[ℂ] ℂ) v s

theorem levels_at (f : (∀ x, S x) → ℝ) (v : Content S) (b : ∀ x, S x) : levels f v b = f b * v b := by
  rw [levels, ContinuousLinearMap.sum_apply, eval_sum, Finset.sum_eq_single b (fun b' _ h => ?_) fun h => absurd (Finset.mem_univ b) h]
  · simp [pure]
  · simp [pure, h.symm]

/-- The energy of levels is self-adjoint. -/
theorem levels_self (f : (∀ x, S x) → ℝ) (u v : Content S) : ⟪levels f u, v⟫_ℂ = ⟪u, levels f v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [levels_at, levels_at]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **What is given at one place.** `R` is the curvature of space at this place and `level a` the energy of the content of this place in its level `a`. Both are functions of the logarithm of the determinant of the metric at this place. -/
structure Site (T : Type*) where
  R : ℝ → ℝ
  level : T → ℝ → ℝ

/-- Both are smooth, to every order. -/
structure Site.Smooth {T : Type*} (C : Site T) : Prop where
  R : ∀ n : ℕ, ContDiff ℝ n C.R
  level : ∀ a, ∀ n : ℕ, ContDiff ℝ n (C.level a)

/-- **The equations of gravity at finitely many places that do not act on one another**, without the momentum rules. -/
noncomputable def alone (Λ : ℝ) (C : ∀ x, Site (S x)) : World X (Content S) where
  Λ := Λ
  R x q := (C x).R (logs q (x, 2))
  a := order
  r _ _ := 0
  d _ _ := 0
  E x q := levels fun b => (C x).level (b x) (logs q (x, 2))
  β _ _ _ := 0
  δ _ _ := 0
  P _ _ := 0

/-- These equations satisfy everything that the theorems about time ask of the equations. -/
theorem alone_good (Λ : ℝ) {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) (n : ℕ) : (alone Λ C).Good n where
  R x := ((o x).R _).comp_contDiffOn (logs_smooth _)
  a x i := order_smooth x i
  r _ := contDiffOn_const
  d _ := contDiffOn_const
  E x := by
    show ContDiffOn ℝ _ (fun q => levels fun b => (C x).level (b x) (logs q (x, 2))) _
    unfold levels
    exact ContDiffOn.sum fun b _ => (((o x).level (b x) _).comp_contDiffOn (logs_smooth _)).smul contDiffOn_const
  β _ _ := contDiffOn_const
  δ _ := contDiffOn_const
  P _ := contDiffOn_const
  self _ _ _ := levels_self _
  self' _ _ _ u v := by simp [alone]

/-- **States that are functions of the logarithms.** If `Φ` solves for each place the equation with the constant numbers `c`, the state `Φ (logs q)` obeys all the equations of gravity. -/
theorem obeyed_of_logs {Λ : ℝ} {C : ∀ x, Site (S x)} {K : ℝ} (K0 : K ≠ 0) {Φ : (X × Fin 3 → ℝ) → Content S} (s : ContDiff ℝ 2 Φ)
    (eq : ∀ x y, ∑ k, ∑ l, c k l • part (part Φ (x, k)) (x, l) y = (-(K ^ 2 * (Real.exp (y (x, 2)) * ((C x).R (y (x, 2)) - 2 * Λ)))) • Φ y + (K * Real.exp (y (x, 2) / 2)) • levels (fun b => (C x).level (b x) (y (x, 2))) (Φ y)) :
    (alone Λ C).Obeyed K fun q => Φ (logs q) where
  energy x := by
    refine ⟨along₁ Φ, along₂ Φ, s.continuous.comp_continuousOn logs_cont, along₁_cont s, along₂_cont s, state_slope s, state_slope₂ s, fun q hq => ?_⟩
    have a := logs_all (Φ := Φ) hq x
    have d := det_pos hq x
    rw [eq x (logs q), logs_det, Real.exp_log d, Real.exp_half, Real.exp_log d] at a
    have r := Real.sqrt_pos.mpr d
    have r2 := Real.mul_self_sqrt d.le
    have kc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0
    simp only [alone, Complex.coe_smul, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, add_zero, mul_zero, half, pot, ContinuousLinearMap.smul_apply]
    rw [← smul_add, a, logs_det]
    obtain ⟨g, hg⟩ : ∃ g, g = √(met q x).det := ⟨_, rfl⟩
    rw [← hg] at r r2 ⊢
    rw [← r2]
    have gc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.ne'
    simp only [← Complex.coe_smul, smul_add, smul_smul]
    congr 2
    · push_cast; field_simp
    · push_cast; field_simp
  push y := by
    refine ⟨along₁ Φ, along₂ Φ, s.continuous.comp_continuousOn logs_cont, along₁_cont s, along₂_cont s, state_slope s, state_slope₂ s, fun q hq => ?_⟩
    simp [alone, half]
end

section
/-! ### Part D. Products -/

section
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A product of functions, one of each variable. -/
noncomputable def prod (f : J → ℝ → ℂ) (y : J → ℝ) : ℂ := ∏ m, f m (y m)

theorem prod_slope {f : J → ℝ → ℂ} {m : J} {g : ℝ → ℂ} (d : ∀ t, HasDerivAt (f m) (g t) t) (y : J → ℝ) : HasDerivAt (fun t : ℝ => prod f (y + t • along m)) (prod (update f m g) y) 0 := by
  have e : ∀ t : ℝ, prod f (y + t • along m) = f m (y m + t) * ∏ x ∈ Finset.univ.erase m, f x (y x) := fun t => by
    rw [prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
    congr 1
    · simp [along_self]
    · exact Finset.prod_congr rfl fun x hx => by simp [along_other (Finset.ne_of_mem_erase hx)]
  have e' : prod (update f m g) y = g (y m) * ∏ x ∈ Finset.univ.erase m, f x (y x) := by
    rw [prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m), update_self]
    congr 1
    exact Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [e, e']
  refine HasDerivAt.mul_const ?_ _
  have := (hasDerivAt_id (0 : ℝ)).const_add (y m)
  have h := d (y m)
  rw [← add_zero (y m)] at h
  simpa using h.scomp (0 : ℝ) this

omit [DecidableEq J] in
theorem prod_smooth {f : J → ℝ → ℂ} {n : WithTop ℕ∞} (s : ∀ m, ContDiff ℝ n (f m)) : ContDiff ℝ n (prod f) :=
  contDiff_prod fun m _ => (s m).comp (contDiff_apply ℝ ℝ m)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {β : Type*} [Fintype β]

/-- A sum of products with values in the content. -/
noncomputable def sums (f : β → J → ℝ → ℂ) (w : β → W) (y : J → ℝ) : W := ∑ j, prod (f j) y • w j

omit [DecidableEq J] in
theorem sums_smooth {f : β → J → ℝ → ℂ} {n : WithTop ℕ∞} (s : ∀ j m, ContDiff ℝ n (f j m)) (w : β → W) : ContDiff ℝ n (sums f w) :=
  ContDiff.sum fun j _ => (((ContinuousLinearMap.id ℂ ℂ).smulRight (w j)).restrictScalars ℝ).contDiff.comp (prod_smooth (s j))

/-- The slope of a sum of products along one variable. -/
theorem part_sums {f : β → J → ℝ → ℂ} (s : ∀ j m, ContDiff ℝ 1 (f j m)) (w : β → W) {m : J} {g : β → ℝ → ℂ} (d : ∀ j t, HasDerivAt (f j m) (g j t) t) : part (sums f w) m = sums (fun j => update (f j) m (g j)) w := by
  funext y
  have a : HasDerivAt (fun t : ℝ => sums f w (y + t • along m)) (sums (fun j => update (f j) m (g j)) w y) 0 := HasDerivAt.fun_sum fun j _ => (prod_slope (d j) y).smul_const (w j)
  have l : HasDerivAt (fun t : ℝ => y + t • along m) (along m) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along m)).const_add y
  have b := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => y + t • along m) (0 : ℝ) ((sums_smooth s w).differentiable le_rfl (y + (0 : ℝ) • along m)).hasFDerivAt l
  rw [zero_smul, add_zero] at b
  exact b.unique a
end

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The product splits into the part of the place `x` and the part of the other places. -/
theorem prod_split (f : X × Fin 3 → ℝ → ℂ) (x : X) (y : X × Fin 3 → ℝ) : prod f y = f (x, 0) (y (x, 0)) * f (x, 1) (y (x, 1)) * f (x, 2) (y (x, 2)) * ∏ x' ∈ Finset.univ.erase x, ∏ k, f (x', k) (y (x', k)) := by
  rw [prod, Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Fin.prod_univ_three]

theorem rest_update (f : X × Fin 3 → ℝ → ℂ) (x : X) (k : Fin 3) (g : ℝ → ℂ) (y : X × Fin 3 → ℝ) : ∏ x' ∈ Finset.univ.erase x, ∏ l, update f (x, k) g (x', l) (y (x', l)) = ∏ x' ∈ Finset.univ.erase x, ∏ l, f (x', l) (y (x', l)) :=
  Finset.prod_congr rfl fun x' hx => Finset.prod_congr rfl fun l _ => by rw [update_of_ne fun h => Finset.ne_of_mem_erase hx (congrArg Prod.fst h)]

/-! ### Part E. One place -/

/-- **The equation of one place**, for the part `u` of the wave that depends on the logarithm `t` of the determinant. The wave of this place is `exp (i K (σ.1 ℓ₁ + σ.2 ℓ₂)) u(t)`, with the logarithms `ℓ₁`, `ℓ₂` of the first two minors, and the content of this place is in the level `a`. -/
structure Radial {T : Type*} (K Λ : ℝ) (C : Site T) (σ : ℝ × ℝ) (a : T) (u u₁ u₂ : ℝ → ℂ) : Prop where
  slope : ∀ t, HasDerivAt u (u₁ t) t
  slope₁ : ∀ t, HasDerivAt u₁ (u₂ t) t
  cont : Continuous u₂
  equation : ∀ t, -(3 / 2) * u₂ t - Complex.I * K * ((σ.1 + 2 * σ.2 : ℝ) : ℂ) * u₁ t - (K : ℂ) ^ 2 * (σ.1 : ℂ) ^ 2 / 2 * u t
    = ((-(K ^ 2 * (Real.exp t * (C.R t - 2 * Λ))) + K * Real.exp (t / 2) * C.level a t : ℝ) : ℂ) * u t

/-- The square of the momentum that belongs to `t`. Where it is positive the universe does not stop at this place. -/
noncomputable def square {T : Type*} (Λ : ℝ) (C : Site T) (σ : ℝ × ℝ) (t : ℝ) : ℝ := σ.1 ^ 2 / 3 + (σ.1 + 2 * σ.2) ^ 2 / 9 + 2 / 3 * (Real.exp t * (2 * Λ - C.R t))

/-- The energy of the content for one step of `t`, before it is divided by the momentum. -/
noncomputable def pace {T : Type*} (C : Site T) (a : T) (t : ℝ) : ℝ := Real.exp (t / 2) * C.level a t / 3

/-- The quick phase that takes the term with one slope out of the equation of one place. -/
noncomputable def drift (K : ℝ) (σ : ℝ × ℝ) (t : ℝ) : ℂ := Complex.exp (((-(K * (σ.1 + 2 * σ.2) / 3 * t) : ℝ) : ℂ) * Complex.I)

theorem drift_moves (K : ℝ) (σ : ℝ × ℝ) (t : ℝ) : HasDerivAt (drift K σ) (((-(K * (σ.1 + 2 * σ.2) / 3) : ℝ) : ℂ) * Complex.I * drift K σ t) t := by
  have a : HasDerivAt (fun t : ℝ => -(K * (σ.1 + 2 * σ.2) / 3 * t)) (-(K * (σ.1 + 2 * σ.2) / 3)) t := by simpa using ((hasDerivAt_id t).const_mul (K * (σ.1 + 2 * σ.2) / 3)).neg
  exact (a.ofReal_comp.mul_const Complex.I).cexp.congr_deriv (mul_comm _ _)

/-- **Without the quick phase the equation of one place is `w'' + (K² P² + 2 K h) w = 0`**, with `P² = square` and `h = pace`. -/
theorem radial_of {T : Type*} {K Λ : ℝ} {C : Site T} {σ : ℝ × ℝ} {a : T} (cR : Continuous C.R) (cl : Continuous (C.level a)) {w w₁ : ℝ → ℂ} (d : ∀ t, HasDerivAt w (w₁ t) t)
    (d₁ : ∀ t, HasDerivAt w₁ (-(((K ^ 2 * square Λ C σ t + 2 * K * pace C a t : ℝ) : ℂ) * w t)) t) :
    ∃ u₁ u₂, Radial K Λ C σ a (fun t => drift K σ t * w t) u₁ u₂ := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = ((-(K * (σ.1 + 2 * σ.2) / 3) : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have dp : ∀ t, HasDerivAt (drift K σ) (s * drift K σ t) t := fun t => hs ▸ drift_moves K σ t
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have cw₁ : Continuous w₁ := continuous_iff_continuousAt.mpr fun t => (d₁ t).continuousAt
  have cp : Continuous (drift K σ) := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  refine ⟨fun t => drift K σ t * (s * w t + w₁ t), fun t => drift K σ t * (s ^ 2 * w t + 2 * s * w₁ t - ((K ^ 2 * square Λ C σ t + 2 * K * pace C a t : ℝ) : ℂ) * w t), fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩
  · exact ((dp t).mul (d t)).congr_deriv (by ring)
  · exact ((dp t).mul (((d t).const_mul s).add (d₁ t))).congr_deriv (by rw [Pi.add_apply]; ring)
  · unfold square pace
    fun_prop
  · have i := Complex.I_sq
    rw [hs, square, pace]
    push_cast
    linear_combination (drift K σ t * (-(1 / 6) * K ^ 2 * (σ.1 + 2 * σ.2) ^ 2 * w t + K ^ 2 * (σ.1 + 2 * σ.2) ^ 2 / 3 * w t)) * i

/-- **The equation of one place has solutions** for all numbers `σ`, every level of the content, and every value and slope at one point. -/
theorem one_place {T : Type*} (K Λ : ℝ) {C : Site T} (cR : Continuous C.R) {a : T} (cl : Continuous (C.level a)) (σ : ℝ × ℝ) (t₀ : ℝ) (y z : ℂ) :
    ∃ u u₁ u₂, Radial K Λ C σ a u u₁ u₂ ∧ u t₀ = y ∧ u₁ t₀ = z := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = ((-(K * (σ.1 + 2 * σ.2) / 3) : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have dn : drift K σ t₀ ≠ 0 := Complex.exp_ne_zero _
  have cm : Continuous fun t => ((K ^ 2 * square Λ C σ t + 2 * K * pace C a t : ℝ) : ℂ) := by
    unfold square pace
    fun_prop
  obtain ⟨v, v0, dv⟩ := Solve.exists_at (X := ℂ × ℂ) (A := fun t => ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (-(((K ^ 2 * square Λ C σ t + 2 * K * pace C a t : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ))).restrictScalars ℝ) (fun v => by
    show Continuous fun t => (v.2, -(((K ^ 2 * square Λ C σ t + 2 * K * pace C a t : ℝ) : ℂ) * v.1))
    fun_prop) t₀ (y / drift K σ t₀, z / drift K σ t₀ - s * (y / drift K σ t₀))
  have d₁ : ∀ t, HasDerivAt (fun t => (v t).1) (v t).2 t := fun t => (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (dv t)
  have d₂ : ∀ t, HasDerivAt (fun t => (v t).2) (-(((K ^ 2 * square Λ C σ t + 2 * K * pace C a t : ℝ) : ℂ) * (v t).1)) t := fun t => (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (dv t)
  obtain ⟨u₁, u₂, r⟩ := radial_of (Λ := Λ) (σ := σ) cR cl d₁ d₂
  have e : u₁ t₀ = s * drift K σ t₀ * (v t₀).1 + drift K σ t₀ * (v t₀).2 := (r.slope t₀).unique ((hs ▸ drift_moves K σ t₀ : HasDerivAt (drift K σ) (s * drift K σ t₀) t₀).mul (d₁ t₀))
  refine ⟨_, u₁, u₂, r, ?_, ?_⟩
  · simp only [v0]
    field_simp
  · rw [e, v0]
    field_simp
    ring
end

section
/-! ### Part F. All places -/

variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- A quick wave in one variable. -/
noncomputable def quick (K s t : ℝ) : ℂ := Complex.exp (((K * s * t : ℝ) : ℂ) * Complex.I)

theorem quick_moves (K s : ℝ) (A : ℂ) (t : ℝ) : HasDerivAt (fun t => A * quick K s t) (A * (((K * s : ℝ) : ℂ) * Complex.I) * quick K s t) t := by
  have a : HasDerivAt (fun t : ℝ => K * s * t) (K * s) t := by simpa using (hasDerivAt_id t).const_mul (K * s)
  exact (((a.ofReal_comp.mul_const Complex.I).cexp).const_mul A).congr_deriv (by rw [quick]; ring)

theorem quick_smooth (K s : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (quick K s) := by
  have : ContDiff ℝ n fun t : ℝ => ((K * s * t : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (this.mul contDiff_const).cexp

/-- The three functions of one place: two quick waves, and the part that depends on the determinant. -/
noncomputable def three (K : ℝ) (σ : ℝ × ℝ) (u : ℝ → ℂ) : Fin 3 → ℝ → ℂ := ![quick K σ.1, quick K σ.2, u]

/-- **The states.** There is one numbered wave for each `κ`. It is a sum over the levels `b`, with any amplitudes `α κ b`, of products over the places of `exp (i K (σ.1 ℓ₁ + σ.2 ℓ₂)) u (ℓ₃)`, where `ℓ₁`, `ℓ₂`, `ℓ₃` are the logarithms of the three minors of the metric at the place. -/
noncomputable def state {κ : Type*} [Fintype κ] (K : ℝ) (σ : κ → X → ℝ × ℝ) (α : κ → (∀ x, S x) → ℂ) (u : κ → ∀ x, S x → ℝ → ℂ) (q : X × Pair → ℝ) : Content S :=
  ∑ k, ∑ b, (α k b * ∏ x, (quick K (σ k x).1 (logs q (x, 0)) * quick K (σ k x).2 (logs q (x, 1)) * u k x (b x) (logs q (x, 2)))) • pure b

/-- The functions that are multiplied in the state. -/
noncomputable def factors {κ : Type*} (K : ℝ) (σ : κ → X → ℝ × ℝ) (u : κ → ∀ x, S x → ℝ → ℂ) (j : κ × ∀ x, S x) (m : X × Fin 3) : ℝ → ℂ := three K (σ j.1 m.1) (u j.1 m.1 (j.2 m.1)) m.2

theorem state_is {κ : Type*} [Fintype κ] (K : ℝ) (σ : κ → X → ℝ × ℝ) (α : κ → (∀ x, S x) → ℂ) (u : κ → ∀ x, S x → ℝ → ℂ) (q : X × Pair → ℝ) :
    state K σ α u q = sums (factors K σ u) (fun j => α j.1 j.2 • pure j.2) (logs q) := by
  rw [state, sums, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, mul_comm, prod, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, factors, three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem radial_smooth {T : Type*} {K Λ : ℝ} {C : Site T} {σ : ℝ × ℝ} {a : T} {u u₁ u₂ : ℝ → ℂ} (r : Radial K Λ C σ a u u₁ u₂) : ContDiff ℝ 1 u₁ ∧ ContDiff ℝ 2 u := by
  have e₁ : deriv u₁ = u₂ := funext fun t => (r.slope₁ t).deriv
  have e : deriv u = u₁ := funext fun t => (r.slope t).deriv
  have one : ContDiff ℝ 1 u₁ := contDiff_one_iff_deriv.mpr ⟨fun t => (r.slope₁ t).differentiableAt, e₁ ▸ r.cont⟩
  refine ⟨one, ?_⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun t => (r.slope t).differentiableAt, fun h => absurd h (by decide), e ▸ one⟩

/-- The slopes of the three functions of one place. -/
noncomputable def three₁ (K : ℝ) (σ : ℝ × ℝ) (u₁ : ℝ → ℂ) : Fin 3 → ℝ → ℂ := ![fun t => ((K * σ.1 : ℝ) : ℂ) * Complex.I * quick K σ.1 t, fun t => ((K * σ.2 : ℝ) : ℂ) * Complex.I * quick K σ.2 t, u₁]

/-- The second slopes of the three functions of one place. -/
noncomputable def three₂ (K : ℝ) (σ : ℝ × ℝ) (u₂ : ℝ → ℂ) : Fin 3 → ℝ → ℂ := ![fun t => (((K * σ.1 : ℝ) : ℂ) * Complex.I) ^ 2 * quick K σ.1 t, fun t => (((K * σ.2 : ℝ) : ℂ) * Complex.I) ^ 2 * quick K σ.2 t, u₂]

section
variable {T : Type*} {K Λ : ℝ} {C : Site T} {σ : ℝ × ℝ} {a : T} {u u₁ u₂ : ℝ → ℂ}

theorem three_moves (r : Radial K Λ C σ a u u₁ u₂) (k : Fin 3) (t : ℝ) : HasDerivAt (three K σ u k) (three₁ K σ u₁ k t) t := by
  fin_cases k
  · show HasDerivAt (quick K σ.1) (((K * σ.1 : ℝ) : ℂ) * Complex.I * quick K σ.1 t) t
    simpa using quick_moves K σ.1 1 t
  · show HasDerivAt (quick K σ.2) (((K * σ.2 : ℝ) : ℂ) * Complex.I * quick K σ.2 t) t
    simpa using quick_moves K σ.2 1 t
  · exact r.slope t

theorem three₁_moves (r : Radial K Λ C σ a u u₁ u₂) (k : Fin 3) (t : ℝ) : HasDerivAt (three₁ K σ u₁ k) (three₂ K σ u₂ k t) t := by
  fin_cases k
  · exact (quick_moves K σ.1 _ t).congr_deriv (by show _ = (((K * σ.1 : ℝ) : ℂ) * Complex.I) ^ 2 * quick K σ.1 t; ring)
  · exact (quick_moves K σ.2 _ t).congr_deriv (by show _ = (((K * σ.2 : ℝ) : ℂ) * Complex.I) ^ 2 * quick K σ.2 t; ring)
  · exact r.slope₁ t

theorem three_smooth (r : Radial K Λ C σ a u u₁ u₂) (k : Fin 3) : ContDiff ℝ 2 (three K σ u k) ∧ ContDiff ℝ 1 (three₁ K σ u₁ k) := by
  fin_cases k
  · exact ⟨quick_smooth _ _, contDiff_const.mul (quick_smooth _ _)⟩
  · exact ⟨quick_smooth _ _, contDiff_const.mul (quick_smooth _ _)⟩
  · exact ⟨(radial_smooth r).2, (radial_smooth r).1⟩

/-- The equation of one place for the product of its three functions. -/
theorem three_equation (r : Radial K Λ C σ a u u₁ u₂) (F : X × Fin 3 → ℝ → ℂ) (x : X) (hF : ∀ k, F (x, k) = three K σ u k) (y : X × Fin 3 → ℝ) :
    ∑ k, ∑ l, (c k l : ℂ) * prod (update (update F (x, k) (three₁ K σ u₁ k)) (x, l) (if l = k then three₂ K σ u₂ l else three₁ K σ u₁ l)) y
      = ((-(K ^ 2 * (Real.exp (y (x, 2)) * (C.R (y (x, 2)) - 2 * Λ))) + K * Real.exp (y (x, 2) / 2) * C.level a (y (x, 2)) : ℝ) : ℂ) * prod F y := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := c_is
  have e := r.equation (y (x, 2))
  have i := Complex.I_sq
  simp only [prod_split _ x, rest_update, hF, Fin.sum_univ_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ x' ∈ Finset.univ.erase x, ∏ k, F (x', k) (y (x', k)) := ⟨_, rfl⟩
  rw [← hA]
  simp [hF, three, three₁, three₂] at e ⊢
  linear_combination (quick K σ.1 (y (x, 0)) * quick K σ.2 (y (x, 1)) * A) * e + (quick K σ.1 (y (x, 0)) * quick K σ.2 (y (x, 1)) * A * K ^ 2 * σ.1 ^ 2 / 2 * u (y (x, 2))) * i
end

section
variable {κ : Type*} [Fintype κ] {K Λ : ℝ} {C : ∀ x, Site (S x)} {σ : κ → X → ℝ × ℝ} {u u₁ u₂ : κ → ∀ x, S x → ℝ → ℂ}

/-- **Products of solutions obey the equations of gravity at every place.** For each wave `κ`, each place and each level let `u κ x a` solve the equation of one place. Then the state with any amplitudes `α` obeys all equations. -/
theorem state_obeys (K0 : K ≠ 0) (r : ∀ k x a, Radial K Λ (C x) (σ k x) a (u k x a) (u₁ k x a) (u₂ k x a)) (α : κ → (∀ x, S x) → ℂ) : (alone Λ C).Obeyed K (state K σ α u) := by
  have e : state K σ α u = fun q => sums (factors K σ u) (fun j => α j.1 j.2 • pure j.2) (logs q) := funext fun q => state_is K σ α u q
  have s : ∀ (j : κ × ∀ x, S x) m, ContDiff ℝ 2 (factors K σ u j m) := fun j m => (three_smooth (r j.1 m.1 (j.2 m.1)) m.2).1
  have s₁ : ∀ (j : κ × ∀ x, S x) m, ContDiff ℝ 1 (factors K σ u j m) := fun j m => (s j m).of_le one_le_two
  rw [e]
  refine obeyed_of_logs K0 (sums_smooth s _) fun x y => ?_
  have p₁ : ∀ k, part (sums (factors K σ u) fun j => α j.1 j.2 • pure j.2) (x, k) = sums (fun j => update (factors K σ u j) (x, k) (three₁ K (σ j.1 x) (u₁ j.1 x (j.2 x)) k)) fun j => α j.1 j.2 • pure j.2 := fun k =>
    part_sums s₁ _ fun j t => three_moves (r j.1 x (j.2 x)) k t
  have p₂ : ∀ k l, part (part (sums (factors K σ u) fun j => α j.1 j.2 • pure j.2) (x, k)) (x, l)
      = sums (fun j => update (update (factors K σ u j) (x, k) (three₁ K (σ j.1 x) (u₁ j.1 x (j.2 x)) k)) (x, l) (if l = k then three₂ K (σ j.1 x) (u₂ j.1 x (j.2 x)) l else three₁ K (σ j.1 x) (u₁ j.1 x (j.2 x)) l)) fun j => α j.1 j.2 • pure j.2 := fun k l => by
    rw [p₁ k]
    refine part_sums (fun j m => ?_) _ fun j t => ?_
    · by_cases h : m = (x, k)
      · subst h
        rw [update_self]
        exact (three_smooth (r j.1 x (j.2 x)) k).2
      · rw [update_of_ne h]
        exact s₁ j m
    · by_cases h : l = k
      · subst h
        rw [update_self, if_pos rfl]
        exact three₁_moves (r j.1 x (j.2 x)) l t
      · rw [update_of_ne fun h' => h (congrArg Prod.snd h'), if_neg h]
        exact three_moves (r j.1 x (j.2 x)) l t
  simp only [p₂, sums, Finset.smul_sum, map_sum]
  rw [to_front, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := three_equation (r j.1 x (j.2 x)) (factors K σ u j) x (fun k => rfl) y
  have v := congrArg (fun z : ℂ => (z * α j.1 j.2) • (pure j.2 : Content S)) h
  simp only [Finset.sum_mul, Finset.sum_smul] at v
  simp only [map_smul, levels_pure, smul_smul, ← Complex.coe_smul, mul_assoc] at v ⊢
  rw [v, ← add_smul]
  congr 1
  push_cast
  ring

/-! ### Part G. There are such states, and they are not zero -/

omit [Fintype X] [DecidableEq X] in
/-- There is a metric with any given logarithms of the minors. -/
theorem logs_onto (y : X × Fin 3 → ℝ) : ∃ q ∈ U X, logs q = y := by
  let q : X × Pair → ℝ := fun i => if i.2.1.1 = i.2.1.2 then ![Real.exp (y (i.1, 0)), Real.exp (y (i.1, 1) - y (i.1, 0)), Real.exp (y (i.1, 2) - y (i.1, 1))] i.2.1.1 else 0
  have m : ∀ x k, minor (here q x) k = Real.exp (y (x, k)) := fun x k => by
    fin_cases k
    · simp [minor, here, q, pair]
    · simp [minor, here, q, pair, ← Real.exp_add]
    · simp [minor, det_sym, here, q, pair, ← Real.exp_add]
  refine ⟨q, fun x => (pos_iff _).mpr ⟨?_, ?_, ?_⟩, funext fun m' => by rw [logs, m, Real.log_exp]⟩
  · exact lt_of_lt_of_eq (Real.exp_pos _) (m x 0).symm
  · exact lt_of_lt_of_eq (Real.exp_pos _) (m x 1).symm
  · exact lt_of_lt_of_eq (Real.exp_pos _) (m x 2).symm

end
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

theorem quick_add (K s t t' : ℝ) : quick K s (t + t') = quick K s t * quick K s t' := by
  rw [quick, quick, quick, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem quick_zero (K s : ℝ) : quick K s 0 = 1 := by simp [quick]

theorem quick_ne {K : ℝ} (K0 : K ≠ 0) {s s' : ℝ} (h : ∀ t, quick K s t = quick K s' t) : s = s' := by
  have d := quick_moves K s 1 0
  have d' := quick_moves K s' 1 0
  simp only [one_mul] at d d'
  rw [show quick K s = quick K s' from funext h] at d
  have e := d.unique d'
  simpa [quick_zero, K0] using e

/-- The quick waves in the first two logarithms of all places, as a map that turns sums into products. -/
noncomputable def sound (K : ℝ) (σ : X → ℝ × ℝ) : Multiplicative (X → ℝ × ℝ) →* ℂ where
  toFun e := ∏ x, (quick K (σ x).1 (e.toAdd x).1 * quick K (σ x).2 (e.toAdd x).2)
  map_one' := by simp [quick_zero]
  map_mul' e e' := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [toAdd_mul, Pi.add_apply, Prod.fst_add, Prod.snd_add, quick_add]
    ring

theorem sound_ne {K : ℝ} (K0 : K ≠ 0) : Injective (sound (X := X) K) := fun σ σ' h => by
  have at1 : ∀ (σ : X → ℝ × ℝ) x (v : ℝ × ℝ), sound K σ (Multiplicative.ofAdd (Pi.single x v)) = quick K (σ x).1 v.1 * quick K (σ x).2 v.2 := fun σ x v => by
    show ∏ x', (quick K (σ x').1 ((Pi.single x v : X → ℝ × ℝ) x').1 * quick K (σ x').2 ((Pi.single x v : X → ℝ × ℝ) x').2) = _
    rw [Fintype.prod_eq_single x fun x' hx => by simp [hx, quick_zero], Pi.single_eq_same]
  funext x
  refine Prod.ext (quick_ne K0 fun t => ?_) (quick_ne K0 fun t => ?_)
  · have := at1 σ x (t, 0)
    rw [h, at1] at this
    simpa [quick_zero] using this.symm
  · have := at1 σ x (0, t)
    rw [h, at1] at this
    simpa [quick_zero] using this.symm

theorem state_at {κ : Type*} [Fintype κ] (K : ℝ) (σ : κ → X → ℝ × ℝ) (α : κ → (∀ x, S x) → ℂ) (u : κ → ∀ x, S x → ℝ → ℂ) (q : X × Pair → ℝ) (b : ∀ x, S x) :
    state K σ α u q b = ∑ k, α k b * ∏ x, (quick K (σ k x).1 (logs q (x, 0)) * quick K (σ k x).2 (logs q (x, 1)) * u k x (b x) (logs q (x, 2))) := by
  rw [state, eval_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_sum, Finset.sum_eq_single b (fun b' _ h => by simp [pure, h.symm]) fun h => absurd (Finset.mem_univ b) h]
  simp [pure]

/-- **The state is not zero** if one amplitude is not zero, the waves `κ` have different numbers `σ`, and the functions `u` are not zero at the sizes `τ`. -/
theorem state_ne {κ : Type*} [Fintype κ] {K : ℝ} (K0 : K ≠ 0) {σ : κ → X → ℝ × ℝ} (other : Injective σ) {α : κ → (∀ x, S x) → ℂ} {k : κ} {b : ∀ x, S x} (hα : α k b ≠ 0) {u : κ → ∀ x, S x → ℝ → ℂ} {τ : X → ℝ} (hu : ∀ k x a, u k x a (τ x) ≠ 0) :
    ∃ q ∈ U X, (∀ x, logs q (x, 2) = τ x) ∧ state K σ α u q ≠ 0 := by
  by_contra no
  push_neg at no
  have z : ∑ k, (α k b * ∏ x, u k x (b x) (τ x)) • (sound K (σ k) : Multiplicative (X → ℝ × ℝ) → ℂ) = 0 := by
    funext e
    obtain ⟨q, hq, l⟩ := logs_onto fun m : X × Fin 3 => ![(e.toAdd m.1).1, (e.toAdd m.1).2, τ m.1] m.2
    have h := state_at K σ α u q b
    rw [no q hq fun x => by rw [l]; rfl, l] at h
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h.symm
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    congr 1
    show _ * ∏ x, (quick K (σ k x).1 (e.toAdd x).1 * quick K (σ k x).2 (e.toAdd x).2) = _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => mul_comm _ _
  have i := (linearIndependent_monoidHom (Multiplicative (X → ℝ × ℝ)) ℂ).comp (fun k => sound K (σ k)) ((sound_ne K0).comp other)
  have := Fintype.linearIndependent_iff.mp i _ z k
  exact mul_ne_zero hα (Finset.prod_ne_zero_iff.mpr fun x _ => hu k x (b x)) this

/-- **There are states that obey the equations of gravity at every place.** The places do not act on one another, and the curvature and the energies of the content at a place are functions of the determinant of the metric there. Take any number `K` that is not zero, finitely many waves `κ` with any numbers `σ`, any sizes `τ`, and any values `y` and slopes `z`. Then there are solutions `u` of the equations of one place with these values and slopes at the sizes `τ`. The state made of them obeys every equation, for any amplitudes `α`. If the waves have different `σ`, the values are not zero and one amplitude is not zero, the state is not zero. -/
theorem there_are (Λ : ℝ) {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {K : ℝ} (K0 : K ≠ 0) {κ : Type*} [Fintype κ] (σ : κ → X → ℝ × ℝ) (τ : X → ℝ) (y z : κ → ∀ x, S x → ℂ) :
    ∃ u u₁ u₂ : κ → ∀ x, S x → ℝ → ℂ, (∀ k x a, Radial K Λ (C x) (σ k x) a (u k x a) (u₁ k x a) (u₂ k x a)) ∧ (∀ k x a, u k x a (τ x) = y k x a ∧ u₁ k x a (τ x) = z k x a)
      ∧ ∀ α : κ → (∀ x, S x) → ℂ, (alone Λ C).Obeyed K (state K σ α u) ∧ (Injective σ → (∀ k x a, y k x a ≠ 0) → (∃ k b, α k b ≠ 0) → ∃ q ∈ U X, state K σ α u q ≠ 0) := by
  choose u u₁ u₂ r start using fun k x a => one_place K Λ ((o x).R 0).continuous (((o x).level a 0).continuous) (σ k x) (τ x) (y k x a) (z k x a)
  refine ⟨u, u₁, u₂, r, start, fun α => ⟨state_obeys K0 r α, fun other hy ⟨k, b, h⟩ => ?_⟩⟩
  obtain ⟨q, hq, -, n⟩ := state_ne (τ := τ) (u := u) K0 other h fun k x a => by rw [(start k x a).1]; exact hy k x a
  exact ⟨q, hq, n⟩
end

section
/-! ### Part H. One variable: a wave that only expands or only contracts -/

/-- What is needed of the square `v` of the momentum and of the energy `g` of the content between `lo` and `hi`. -/
structure Going (v g : ℝ → ℝ) (lo hi : ℝ) : Prop where
  less : lo < hi
  sv : ∀ n : ℕ, ContDiff ℝ n v
  sg : ∀ n : ℕ, ContDiff ℝ n g
  pos : ∀ t ∈ Icc lo hi, 0 < v t

/-- The phase that the momentum `√v` adds up to. -/
noncomputable def action (v : ℝ → ℝ) (lo t : ℝ) : ℝ := ∫ s in lo..t, √(v s)

/-- The age of the content, as a phase: the energy `g` divided by the momentum, added up. -/
noncomputable def turned (v g : ℝ → ℝ) (lo t : ℝ) : ℝ := ∫ s in lo..t, g s / √(v s)

section
variable {v g : ℝ → ℝ} {lo hi : ℝ}

theorem action_moves (o : Going v g lo hi) (t : ℝ) : HasDerivAt (action v lo) (√(v t)) t := by
  have c : Continuous fun s => √(v s) := (o.sv 0).continuous.sqrt
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem turned_moves (o : Going v g lo hi) {t : ℝ} (ht : t ∈ Icc lo hi) : HasDerivAt (turned v g lo) (g t / √(v t)) t := by
  have c : Continuous fun s => √(v s) := (o.sv 0).continuous.sqrt
  have cg := (o.sg 0).continuous
  have at' : ∀ s ∈ Icc lo hi, ContinuousAt (fun s => g s / √(v s)) s := fun s hs => cg.continuousAt.div c.continuousAt (Real.sqrt_pos.mpr (o.pos s hs)).ne'
  refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable fun s hs => ?_) ?_ (at' t ht)
  · rw [uIcc_of_le ht.1] at hs
    exact (at' s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt
  · exact (cg.measurable.div c.measurable).stronglyMeasurable.stronglyMeasurableAtFilter

/-- The momentum is smooth near every point where its square is positive. -/
theorem root_at (o : Going v g lo hi) {t : ℝ} (ht : t ∈ Icc lo hi) (n : ℕ) : ContDiffAt ℝ n (fun s => √(v s)) t := (o.sv n).contDiffAt.sqrt (o.pos t ht).ne'

theorem deriv_at {f : ℝ → ℝ} {t : ℝ} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) f t) : ContDiffAt ℝ n (deriv f) t := by
  exact (h.fderiv_right (m := n) (by norm_cast)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem bounded {f : ℝ → ℝ} (c : ContinuousOn f (Icc lo hi)) : ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc lo hi, |f t| ≤ B := by
  obtain ⟨B, h⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  exact ⟨|B|, abs_nonneg _, fun t ht => (h t ht).trans (le_abs_self _)⟩

/-- **The numbers that `Everysize` asks for exist**, and they do not depend on `K`. -/
theorem calm (o : Going v g lo hi) : ∃ K₀ δ P P₂ M M₁ : ℝ, 1 ≤ K₀ ∧ 0 < δ ∧ (∀ t ∈ Icc lo hi, δ ≤ √(v t)) ∧ ∀ K, K₀ ≤ K →
    Sizeweight.Calm K (fun t => √(v t)) (deriv fun t => √(v t)) (deriv (deriv fun t => √(v t))) (action v lo) (fun t => P / δ * t) (fun _ => P / δ) (fun t => g t • (1 : ℂ →L[ℂ] ℂ)) (fun t => deriv g t • (1 : ℂ →L[ℂ] ℂ)) lo hi δ P P₂ M M₁ := by
  have r := fun t ht => root_at (t := t) o ht 2
  have r₁ := fun t ht => deriv_at (n := 1) (r t ht)
  have r₂ := fun t ht => deriv_at (n := 0) (r₁ t ht)
  obtain ⟨m, hm, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr o.less.le) (o.sv 0).continuous.sqrt.continuousOn
  have δ0 : 0 < √(v m) := Real.sqrt_pos.mpr (o.pos m hm)
  obtain ⟨P, P0, hP⟩ := bounded (lo := lo) (hi := hi) fun t ht => (r₁ t ht).continuousAt.continuousWithinAt
  obtain ⟨P₂, -, hP₂⟩ := bounded (lo := lo) (hi := hi) fun t ht => (r₂ t ht).continuousAt.continuousWithinAt
  obtain ⟨M, -, hM⟩ := bounded (lo := lo) (hi := hi) (o.sg 0).continuous.continuousOn
  have dg : ∀ t, ContDiffAt ℝ 0 (deriv g) t := fun t => deriv_at (n := 0) (o.sg 1).contDiffAt
  obtain ⟨M₁, -, hM₁⟩ := bounded (lo := lo) (hi := hi) fun t _ => (dg t).continuousAt.continuousWithinAt
  have one : ∀ a : ℝ, ‖a • (1 : ℂ →L[ℂ] ℂ)‖ = |a| := fun a => by rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  refine ⟨max 1 (max (4 * M / √(v m) ^ 2) (4 * M₁ * (hi - lo) / √(v m) ^ 2)), √(v m), P, P₂, M, M₁, le_max_left _ _, δ0, fun t ht => low ht, fun K hK => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have b := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have b₁ := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  refine ⟨one_pos.trans_le K1, δ0, fun t ht => low ht, fun t ht => ((r t ht).differentiableAt (by norm_num)).hasDerivAt, fun t ht => ((r₁ t ht).differentiableAt (by norm_num)).hasDerivAt, hP, hP₂, fun t _ => action_moves o t,
    fun t _ => by simpa using (hasDerivAt_id t).const_mul (P / √(v m)), fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, fun t ht => (one _).trans_le (hM t ht), fun t ht => (one _).trans_le (hM₁ t ht), (div_le_iff₀ (by positivity)).mp b, (div_le_iff₀ (by positivity)).mp b₁⟩
  · refine (hP t ht).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ δ0]
    exact mul_le_mul_of_nonneg_left (low ht) P0
  · refine ContinuousLinearMap.ext fun z => ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
    ring
  · exact (((o.sg 1).differentiable (by norm_num) t).hasDerivAt).smul_const (1 : ℂ →L[ℂ] ℂ)

/-- The wave that one expects: the root of the momentum below, the quick phase, and the phase of the content. The number `s` is `1` or `-1` and says in which direction the universe goes. -/
noncomputable def guess (v g : ℝ → ℝ) (lo s K t : ℝ) : ℂ := (((√√(v t))⁻¹ : ℝ) : ℂ) * Complex.exp (((-(s * (K * action v lo t + turned v g lo t)) : ℝ) : ℂ) * Complex.I)

/-- **A wave that starts in one direction goes on in this direction**, with an error of the order `1 / K`. Here it is the direction `s = 1`. -/
theorem goes_one (o : Going v g lo hi) : ∃ K₀ B : ℝ, 1 ≤ K₀ ∧ 0 ≤ B ∧ ∀ K, K₀ ≤ K → ∀ w w₁ : ℝ → ℂ, (∀ t, HasDerivAt w (w₁ t) t) → (∀ t, HasDerivAt w₁ (-(((K ^ 2 * v t + 2 * K * g t : ℝ) : ℂ) * w t)) t) →
    w lo = (((√√(v lo))⁻¹ : ℝ) : ℂ) → w₁ lo = -(Complex.I * K * √(v lo) * w lo) → ∀ t ∈ Icc lo hi, ‖w t - guess v g lo 1 K t‖ ≤ B / K := by
  obtain ⟨K₀, δ, P, P₂, M, M₁, K1, δ0, low, q⟩ := calm o
  obtain ⟨N, hN⟩ : ∃ N, N = Everysize.number δ P P₂ M M₁ (√(v lo)) (hi - lo) (P / δ * hi - P / δ * lo) := ⟨_, rfl⟩
  refine ⟨K₀, (√δ)⁻¹ * (2 * √N), K1, by positivity, fun K hK w w₁ d d₁ w0 w0' t ht => ?_⟩
  have q := q K hK
  have K0 := q.K0
  have kc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0.ne'
  have left : lo ∈ Icc lo hi := ⟨le_rfl, o.less.le⟩
  have r0 : 0 < √√(v lo) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (o.pos lo left))
  have rc : (√√(v lo) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0.ne'
  have r2 : (√(v lo) : ℂ) = √√(v lo) * √√(v lo) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have start : action v lo lo = 0 := intervalIntegral.integral_same
  have start' : turned v g lo lo = 0 := intervalIntegral.integral_same
  have T : Onesize.Timeless K (fun t => √(v t)) (fun t => g t • (1 : ℂ →L[ℂ] ℂ)) lo hi w w₁ := by
    refine ⟨fun t _ => d t, fun t ht => (d₁ t).congr_deriv ?_⟩
    rw [Real.sq_sqrt (o.pos t ht).le]
    simp
    ring
  have g1 : Onesize.growing K (fun t => √(v t)) (action v lo) w w₁ lo = 1 := by
    simp only [Onesize.growing, start, w0', w0, mul_zero, OneTime.turn, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul]
    rw [r2]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have s0 : Onesize.shrinking K (fun t => √(v t)) (action v lo) w w₁ lo = 0 := by
    simp only [Onesize.shrinking, start, w0', w0, mul_zero, neg_zero, OneTime.turn, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul]
    rw [r2]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have small : ∀ z : ℂ, ‖z‖ ^ 2 ≤ N / K ^ 2 → ‖z‖ ≤ √N / K := fun z h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div' _ (sq_nonneg K), Real.sqrt_sq K0.le] at this
  have a := small _ (by
    have := Everysize.goes_on o.less q T s0 ht
    rwa [g1, norm_one, one_pow, mul_one, ← hN] at this)
  have b := small (Onesize.growing K (fun t => √(v t)) (action v lo) w w₁ t - Complex.exp (((-turned v g lo t : ℝ) : ℂ) * Complex.I)) (by
    have := Everysize.expands o.less q T (v := fun t => Complex.exp (((-turned v g lo t : ℝ) : ℂ) * Complex.I)) (by simp [g1, start']) (fun s hs => by
      refine (((turned_moves o hs).neg.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
      simp [Onesize.pull]
      ring) ht
    rwa [Branches.weight, g1, s0, norm_one, norm_zero, one_pow, zero_pow two_ne_zero, add_zero, mul_one, ← hN] at this)
  have pt : 0 < √(v t) := Real.sqrt_pos.mpr (o.pos t ht)
  have sum := Onesize.sum_is (K := K) (p := fun t => √(v t)) (action v lo) w w₁ (a := t) pt
  have e : w t - guess v g lo 1 K t = (((√√(v t))⁻¹ : ℝ) : ℂ) * (OneTime.turn (K * -action v lo t) * (Onesize.growing K (fun t => √(v t)) (action v lo) w w₁ t - Complex.exp (((-turned v g lo t : ℝ) : ℂ) * Complex.I))
      + OneTime.turn (K * action v lo t) * Onesize.shrinking K (fun t => √(v t)) (action v lo) w w₁ t) := by
    have f : Complex.exp (((-(1 * (K * action v lo t + turned v g lo t)) : ℝ) : ℂ) * Complex.I) = OneTime.turn (K * -action v lo t) * Complex.exp (((-turned v g lo t : ℝ) : ℂ) * Complex.I) := by
      rw [OneTime.turn, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [guess, f, sum]
    simp only [smul_eq_mul]
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_div_assoc]
  refine mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr δ0) (Real.sqrt_le_sqrt (low t ht))) ?_ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, OneTime.turn_norm, OneTime.turn_norm, one_mul, one_mul]
  linarith [mul_div_assoc 2 (√N) K]

theorem conj_moves {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (d : HasDerivAt f f' t) : HasDerivAt (fun t => (starRingEnd ℂ) (f t)) ((starRingEnd ℂ) f') t :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t d

/-- **The same for both directions.** The start at `lo` is the one of a wave that only goes in the direction `s`. -/
theorem goes_way (o : Going v g lo hi) {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ K₀ B : ℝ, 1 ≤ K₀ ∧ 0 ≤ B ∧ ∀ K, K₀ ≤ K → ∀ w w₁ : ℝ → ℂ, (∀ t, HasDerivAt w (w₁ t) t) → (∀ t, HasDerivAt w₁ (-(((K ^ 2 * v t + 2 * K * g t : ℝ) : ℂ) * w t)) t) →
    w lo = (((√√(v lo))⁻¹ : ℝ) : ℂ) → w₁ lo = -(Complex.I * s * K * √(v lo) * w lo) → ∀ t ∈ Icc lo hi, ‖w t - guess v g lo s K t‖ ≤ B / K := by
  obtain ⟨K₀, B, K1, B0, h⟩ := goes_one o
  refine ⟨K₀, B, K1, B0, fun K hK w w₁ d d₁ w0 w0' t ht => ?_⟩
  rcases hs with rfl | rfl
  · exact h K hK w w₁ d d₁ w0 (by rw [w0']; push_cast; ring) t ht
  · have := h K hK (fun t => (starRingEnd ℂ) (w t)) (fun t => (starRingEnd ℂ) (w₁ t)) (fun t => conj_moves (d t)) (fun t => (conj_moves (d₁ t)).congr_deriv (by rw [map_neg, map_mul, Complex.conj_ofReal]))
      (by beta_reduce; rw [w0, Complex.conj_ofReal]) (by
        beta_reduce
        rw [w0', map_neg, map_mul, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
        push_cast
        ring) t ht
    have e : (starRingEnd ℂ) (guess v g lo (-1) K t) = guess v g lo 1 K t := by
      rw [guess, guess, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      push_cast
      ring
    rw [← e, ← map_sub, Complex.norm_conj] at this
    exact this

theorem action_smooth (o : Going v g lo hi) (n : ℕ) : ContDiffOn ℝ n (action v lo) (Ioo lo hi) := by
  have h : ContDiffOn ℝ (n + 1 : ℕ) (action v lo) (Ioo lo hi) := by
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t _ => (action_moves o t).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    rw [show deriv (action v lo) = fun t => √(v t) from funext fun t => (action_moves o t).deriv]
    exact fun t ht => (root_at o (Ioo_subset_Icc_self ht) n).contDiffWithinAt
  exact h.of_le (by norm_cast; omega)

theorem turned_smooth (o : Going v g lo hi) (n : ℕ) : ContDiffOn ℝ n (turned v g lo) (Ioo lo hi) := by
  have h : ContDiffOn ℝ (n + 1 : ℕ) (turned v g lo) (Ioo lo hi) := by
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (turned_moves o (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    refine ContDiffOn.congr (f := fun t => g t / √(v t)) (fun t ht => ?_) fun t ht => (turned_moves o (Ioo_subset_Icc_self ht)).deriv
    have i := Ioo_subset_Icc_self ht
    exact ((o.sg n).contDiffAt.div (root_at o i n) (Real.sqrt_pos.mpr (o.pos t i)).ne').contDiffWithinAt
  exact h.of_le (by norm_cast; omega)
end
end

section
/-! ### Part I. The state near a quick wave -/

/-- Two products are near each other if their factors are. -/
theorem prod_near {κ : Type*} (s : Finset κ) {A : ℝ} (A1 : 1 ≤ A) {e : ℝ} (e0 : 0 ≤ e) {a b : κ → ℂ} (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (hb : ∀ i ∈ s, ‖b i‖ ≤ A) (h : ∀ i ∈ s, ‖a i - b i‖ ≤ e) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ s.card * A ^ s.card * e ∧ ‖∏ i ∈ s, a i‖ ≤ A ^ s.card ∧ ‖∏ i ∈ s, b i‖ ≤ A ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) (fun j hj => hb j (Finset.mem_insert_of_mem hj)) fun j hj => h j (Finset.mem_insert_of_mem hj)
    have a' := ha i (Finset.mem_insert_self i s)
    have b' := hb i (Finset.mem_insert_self i s)
    have h' := h i (Finset.mem_insert_self i s)
    have A0 : 0 ≤ A := zero_le_one.trans A1
    have P0 : 0 ≤ A ^ s.card := pow_nonneg A0 _
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    refine ⟨?_, ?_, ?_⟩
    · have e' : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j = (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
      rw [e']
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have t₁ := mul_le_mul h' h₂ (norm_nonneg _) e0
      have t₂ := mul_le_mul b' h₁ (norm_nonneg _) A0
      have t₃ : e * A ^ s.card ≤ A * A ^ s.card * e := by
        have := mul_le_mul_of_nonneg_right A1 (mul_nonneg P0 e0)
        linarith
      push_cast
      linarith
    · rw [norm_mul]
      exact mul_le_mul a' h₂ (norm_nonneg _) A0
    · rw [norm_mul]
      exact mul_le_mul b' h₃ (norm_nonneg _) A0

variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **What is chosen for a wave that goes in one direction at each place**: the numbers `σ`, the direction `s` at each place, which is `1` or `-1`, and the range from `lo` to `hi` of the logarithm of the determinant at each place. -/
structure Course (X : Type*) where
  σ : X → ℝ × ℝ
  s : X → ℝ
  lo : X → ℝ
  hi : X → ℝ

/-- In the range the square of the momentum is positive, so that the universe does not stop there. -/
structure Course.Free (D : Course X) (Λ : ℝ) (C : ∀ x, Site (S x)) : Prop where
  way : ∀ x, D.s x = 1 ∨ D.s x = -1
  less : ∀ x, D.lo x < D.hi x
  pos : ∀ x, ∀ t ∈ Icc (D.lo x) (D.hi x), 0 < square Λ (C x) (D.σ x) t

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
/-- If the curvature is at most `2Λ` at every place and the numbers `σ` of each place are not both zero, the universe stops nowhere, and every range is allowed. This holds for example for `R = 0` and `Λ ≥ 0`. -/
theorem free_if {Λ : ℝ} {C : ∀ x, Site (S x)} (flat : ∀ x t, (C x).R t ≤ 2 * Λ) {D : Course X} (way : ∀ x, D.s x = 1 ∨ D.s x = -1) (less : ∀ x, D.lo x < D.hi x) (σ0 : ∀ x, D.σ x ≠ 0) : D.Free Λ C where
  way := way
  less := less
  pos x t _ := by
    have e := mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr (flat x t))
    have a := sq_nonneg (D.σ x).1
    have b := sq_nonneg ((D.σ x).1 + 2 * (D.σ x).2)
    unfold square
    by_contra no
    have a0 : (D.σ x).1 ^ 2 = 0 := by linarith
    have b0 : ((D.σ x).1 + 2 * (D.σ x).2) ^ 2 = 0 := by linarith
    have a1 := pow_eq_zero_iff two_ne_zero |>.mp a0
    have b1 := pow_eq_zero_iff two_ne_zero |>.mp b0
    exact σ0 x (Prod.ext a1 (by show (D.σ x).2 = 0; linarith))

/-- The metrics that are positive at every place and have the logarithm of the determinant in the range. -/
def Course.range (D : Course X) : Set (X × Pair → ℝ) := {q ∈ U X | ∀ x, logs q (x, 2) ∈ Icc (D.lo x) (D.hi x)}

/-- The inner part of the range. It is open. -/
def Course.inner (D : Course X) : Set (X × Pair → ℝ) := {q ∈ U X | ∀ x, logs q (x, 2) ∈ Ioo (D.lo x) (D.hi x)}

/-- **The phase of the quick wave.** -/
noncomputable def phase (Λ : ℝ) (C : ∀ x, Site (S x)) (D : Course X) (q : X × Pair → ℝ) : ℝ :=
  ∑ x, ((D.σ x).1 * logs q (x, 0) + (D.σ x).2 * logs q (x, 1) - ((D.σ x).1 + 2 * (D.σ x).2) / 3 * logs q (x, 2) - D.s x * action (square Λ (C x) (D.σ x)) (D.lo x) (logs q (x, 2)))

/-- **The content that the quick wave carries.** It does not depend on `K`. -/
noncomputable def carried (Λ : ℝ) (C : ∀ x, Site (S x)) (D : Course X) (α : (∀ x, S x) → ℂ) (q : X × Pair → ℝ) : Content S :=
  ∑ b, (α b * ∏ x, ((((√√(square Λ (C x) (D.σ x) (logs q (x, 2))))⁻¹ : ℝ) : ℂ) * Complex.exp (((-(D.s x * turned (square Λ (C x) (D.σ x)) (pace (C x) (b x)) (D.lo x) (logs q (x, 2))) : ℝ) : ℂ) * Complex.I))) • pure b

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
theorem going {D : Course X} {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) (f : D.Free Λ C) (x : X) (a : S x) : Going (square Λ (C x) (D.σ x)) (pace (C x) a) (D.lo x) (D.hi x) where
  less := f.less x
  sv n := contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.mul (contDiff_const.sub ((o x).R n))))
  sg n := ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul ((o x).level a n)).div_const 3
  pos := f.pos x

omit [Fintype X] [DecidableEq X] [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
/-- One factor of the state is near the factor of the quick wave. -/
theorem factor_near {D : Course X} {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) (f : D.Free Λ C) (x : X) (a : S x) :
    ∃ K₀ B A : ℝ, 1 ≤ K₀ ∧ 0 ≤ B ∧ 1 ≤ A ∧ ∀ K, K₀ ≤ K → ∃ u u₁ u₂, Radial K Λ (C x) (D.σ x) a u u₁ u₂ ∧ ∀ t ∈ Icc (D.lo x) (D.hi x),
      ‖u t - drift K (D.σ x) t * guess (square Λ (C x) (D.σ x)) (pace (C x) a) (D.lo x) (D.s x) K t‖ ≤ B / K ∧ ‖u t‖ ≤ A ∧ ‖drift K (D.σ x) t * guess (square Λ (C x) (D.σ x)) (pace (C x) a) (D.lo x) (D.s x) K t‖ ≤ A := by
  obtain ⟨v, hv⟩ : ∃ v, v = square Λ (C x) (D.σ x) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = pace (C x) a := ⟨_, rfl⟩
  have G : Going v g (D.lo x) (D.hi x) := hv ▸ hg ▸ going o f x a
  obtain ⟨K₀, B, K1, B0, near⟩ := goes_way G (f.way x)
  have cr : ContinuousOn (fun t => (√√(v t))⁻¹) (Icc (D.lo x) (D.hi x)) := (G.sv 0).continuous.sqrt.sqrt.continuousOn.inv₀ fun t ht => (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (G.pos t ht))).ne'
  obtain ⟨A, A0, hA⟩ := bounded cr
  refine ⟨K₀, B, A + B + 1, K1, B0, by linarith, fun K hK => ?_⟩
  have K0 : 1 ≤ K := K1.trans hK
  have cm : Continuous fun t => ((K ^ 2 * v t + 2 * K * g t : ℝ) : ℂ) := by
    have := (G.sv 0).continuous
    have := (G.sg 0).continuous
    fun_prop
  obtain ⟨w, w0, dw⟩ := Solve.exists_at (X := ℂ × ℂ) (A := fun t => ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (-(((K ^ 2 * v t + 2 * K * g t : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ))).restrictScalars ℝ) (fun w => by
    show Continuous fun t => (w.2, -(((K ^ 2 * v t + 2 * K * g t : ℝ) : ℂ) * w.1))
    fun_prop) (D.lo x) ((((√√(v (D.lo x)))⁻¹ : ℝ) : ℂ), -(Complex.I * D.s x * K * √(v (D.lo x)) * (((√√(v (D.lo x)))⁻¹ : ℝ) : ℂ)))
  have d₁ : ∀ t, HasDerivAt (fun t => (w t).1) (w t).2 t := fun t => (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (dw t)
  have d₂ : ∀ t, HasDerivAt (fun t => (w t).2) (-(((K ^ 2 * v t + 2 * K * g t : ℝ) : ℂ) * (w t).1)) t := fun t => (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (dw t)
  have n := near K hK _ _ d₁ d₂ (by rw [w0]) (by rw [w0])
  rw [← hv, ← hg]
  obtain ⟨u₁, u₂, r⟩ := radial_of (Λ := Λ) (σ := D.σ x) ((o x).R 0).continuous ((o x).level a 0).continuous d₁ (hv ▸ hg ▸ d₂)
  have unit : ∀ t, ‖drift K (D.σ x) t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have gu : ∀ t ∈ Icc (D.lo x) (D.hi x), ‖guess v g (D.lo x) (D.s x) K t‖ ≤ A := fun t ht => by
    rw [guess, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact hA t ht
  refine ⟨_, u₁, u₂, r, fun t ht => ?_⟩
  have n := n t ht
  have g' := gu t ht
  have le : B / K ≤ B := div_le_self B0 K0
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_sub, norm_mul, unit, one_mul]
    exact n
  · rw [norm_mul, unit, one_mul]
    have := norm_le_norm_add_norm_sub' (w t).1 (guess v g (D.lo x) (D.s x) K t)
    linarith
  · rw [norm_mul, unit, one_mul]
    linarith
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- The state of one wave: `state` with one number `κ`. -/
noncomputable def single (K : ℝ) (D : Course X) (α : (∀ x, S x) → ℂ) (u : ∀ x, S x → ℝ → ℂ) : (X × Pair → ℝ) → Content S := state K (fun _ : Unit => D.σ) (fun _ => α) fun _ => u

theorem single_is (K : ℝ) (D : Course X) (α : (∀ x, S x) → ℂ) (u : ∀ x, S x → ℝ → ℂ) (q : X × Pair → ℝ) :
    single K D α u q = ∑ b, (α b * ((∏ x, (quick K (D.σ x).1 (logs q (x, 0)) * quick K (D.σ x).2 (logs q (x, 1)))) * ∏ x, u x (b x) (logs q (x, 2)))) • pure b := by
  rw [single, state, Fintype.sum_unique]
  simp only [Finset.prod_mul_distrib]

/-- The quick wave, written with the same factors as the state. -/
theorem wave_is (K Λ : ℝ) (C : ∀ x, Site (S x)) (D : Course X) (α : (∀ x, S x) → ℂ) (q : X × Pair → ℝ) :
    Complex.exp (((K * phase Λ C D q : ℝ) : ℂ) * Complex.I) • carried Λ C D α q = ∑ b, (α b * ((∏ x, (quick K (D.σ x).1 (logs q (x, 0)) * quick K (D.σ x).2 (logs q (x, 1))))
      * ∏ x, (drift K (D.σ x) (logs q (x, 2)) * guess (square Λ (C x) (D.σ x)) (pace (C x) (b x)) (D.lo x) (D.s x) K (logs q (x, 2))))) • pure b := by
  rw [carried, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, phase, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, mul_left_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [quick, drift, guess]
  rw [mul_left_comm (Complex.exp _) (((_ : ℝ) : ℂ)), mul_left_comm (Complex.exp _) (((_ : ℝ) : ℂ)), mul_left_comm (Complex.exp _ * Complex.exp _) (((_ : ℝ) : ℂ)), ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_pure (b : ∀ x, S x) : ‖(pure b : Content S)‖ = 1 := by simp [pure]

omit [DecidableEq X] in
theorem rim_norm (K : ℝ) (D : Course X) (q : X × Pair → ℝ) : ‖∏ x, (quick K (D.σ x).1 (logs q (x, 0)) * quick K (D.σ x).2 (logs q (x, 1)))‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun x _ => by rw [norm_mul, quick, quick, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **A state of gravity that is near a quick wave.** Choose for each place the numbers `σ`, a direction, and a range of the determinant in which the universe does not stop. Then there are numbers `K₀`, `A` and `B` such that for every `K ≥ K₀` there are solutions `u` of the equations of one place with the following properties, for all amplitudes `α`. The state made of them obeys the equations of gravity at every place. In the whole range it differs from `exp (i K phase) carried` by at most `B / K`, and its norm is at most `A`, both times the sum of the sizes of the amplitudes. The phase and `carried` do not depend on `K`. -/
theorem wave_fits {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} (f : D.Free Λ C) :
    ∃ K₀ A B : ℝ, 1 ≤ K₀ ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∀ K, K₀ ≤ K → ∃ u u₁ u₂ : ∀ x, S x → ℝ → ℂ, (∀ x a, Radial K Λ (C x) (D.σ x) a (u x a) (u₁ x a) (u₂ x a)) ∧
      ∀ α : (∀ x, S x) → ℂ, (alone Λ C).Obeyed K (single K D α u) ∧ ∀ q ∈ D.range,
        ‖single K D α u q - Complex.exp (((K * phase Λ C D q : ℝ) : ℂ) * Complex.I) • carried Λ C D α q‖ ≤ B / K * ∑ b, ‖α b‖ ∧ ‖single K D α u q‖ ≤ A * ∑ b, ‖α b‖ := by
  choose k b a k1 b0 a1 h using fun j : Σ x, S x => factor_near o f j.1 j.2
  have le : ∀ (g : (Σ x, S x) → ℝ), (∀ j, 0 ≤ g j) → ∀ j, g j ≤ ∑ j, g j := fun g g0 j => Finset.single_le_sum (fun i _ => g0 i) (Finset.mem_univ j)
  have k0 : ∀ j, 0 ≤ k j := fun j => zero_le_one.trans (k1 j)
  have a0 : ∀ j, 0 ≤ a j := fun j => zero_le_one.trans (a1 j)
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + ∑ j, a j := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, b j := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => a0 j]
  have B0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun j _ => b0 j
  have n0 : (0 : ℝ) ≤ (Finset.univ : Finset X).card * A ^ (Finset.univ : Finset X).card := by positivity
  refine ⟨1 + ∑ j, k j, A ^ (Finset.univ : Finset X).card, (Finset.univ : Finset X).card * A ^ (Finset.univ : Finset X).card * B, by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => k0 j], by positivity, mul_nonneg n0 B0, fun K hK => ?_⟩
  have K1 : 1 ≤ K := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => k0 j]
  have K0 : 0 < K := one_pos.trans_le K1
  choose u u₁ u₂ r n using fun x c => h ⟨x, c⟩ K (by linarith [le k k0 ⟨x, c⟩])
  refine ⟨u, u₁, u₂, r, fun α => ⟨state_obeys K0.ne' (fun _ => r) _, fun q hq => ?_⟩⟩
  have near := fun c : ∀ x, S x => prod_near Finset.univ A1 (div_nonneg B0 K0.le) (a := fun x => u x (c x) (logs q (x, 2))) (b := fun x => drift K (D.σ x) (logs q (x, 2)) * guess (square Λ (C x) (D.σ x)) (pace (C x) (c x)) (D.lo x) (D.s x) K (logs q (x, 2)))
    (fun x _ => (n x (c x) _ (hq.2 x)).2.1.trans (by linarith [le a a0 ⟨x, c x⟩])) (fun x _ => (n x (c x) _ (hq.2 x)).2.2.trans (by linarith [le a a0 ⟨x, c x⟩]))
    fun x _ => (n x (c x) _ (hq.2 x)).1.trans (div_le_div_of_nonneg_right (hB ▸ le b b0 ⟨x, c x⟩) K0.le)
  constructor
  · rw [single_is, wave_is, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [← sub_smul, ← mul_sub, ← mul_sub, norm_smul, norm_pure, mul_one, norm_mul, norm_mul, rim_norm, one_mul, mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (near c).1 (norm_nonneg _)
  · rw [single_is, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_smul, norm_pure, mul_one, norm_mul, norm_mul, rim_norm, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (near c).2.1 (norm_nonneg _)

/-! ### Part J. The phase and the content of the wave -/

theorem carried_at (Λ : ℝ) (C : ∀ x, Site (S x)) (D : Course X) (α : (∀ x, S x) → ℂ) (q : X × Pair → ℝ) (b : ∀ x, S x) :
    carried Λ C D α q b = α b * ∏ x, ((((√√(square Λ (C x) (D.σ x) (logs q (x, 2))))⁻¹ : ℝ) : ℂ) * Complex.exp (((-(D.s x * turned (square Λ (C x) (D.σ x)) (pace (C x) (b x)) (D.lo x) (logs q (x, 2))) : ℝ) : ℂ) * Complex.I)) := by
  rw [carried, eval_sum, Finset.sum_eq_single b (fun b' _ h => by simp [pure, h.symm]) fun h => absurd (Finset.mem_univ b) h]
  simp [pure]

/-- The content of the wave is not zero if one amplitude is not zero. -/
theorem carried_ne {Λ : ℝ} {C : ∀ x, Site (S x)} {D : Course X} (f : D.Free Λ C) {α : (∀ x, S x) → ℂ} {b : ∀ x, S x} (h : α b ≠ 0) {q : X × Pair → ℝ} (hq : q ∈ D.range) : carried Λ C D α q ≠ 0 := fun z => by
  have e := carried_at Λ C D α q b
  rw [z] at e
  refine mul_ne_zero h (Finset.prod_ne_zero_iff.mpr fun x _ => mul_ne_zero ?_ (Complex.exp_ne_zero _)) e.symm
  exact Complex.ofReal_ne_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (f.pos x _ (hq.2 x))))).ne'
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- The slope along a straight line. -/
theorem line_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {q : E} (d : HasFDerivAt f f' q) (e : E) : HasDerivAt (fun t : ℝ => f (q + t • e)) (f' e) 0 := by
  have l : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have d' : HasFDerivAt f f' (q + (0 : ℝ) • e) := by rwa [zero_smul, add_zero]
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => q + t • e) (0 : ℝ) d' l

omit [DecidableEq X] in
/-- The inner part of the range is open. -/
theorem inner_open (D : Course X) : IsOpen D.inner := by
  have c : ContinuousOn (fun (q : X × Pair → ℝ) x => logs q (x, 2)) (U X) := continuousOn_pi.mpr fun x => (logs_smooth (m := 0) (x, 2)).continuousOn
  have e : D.inner = U X ∩ (fun (q : X × Pair → ℝ) x => logs q (x, 2)) ⁻¹' univ.pi fun x => Ioo (D.lo x) (D.hi x) := by
    ext q
    simp [Course.inner]
  rw [e]
  exact c.isOpen_inter_preimage U_open (isOpen_set_pi finite_univ fun x _ => isOpen_Ioo)

omit [Fintype X] [DecidableEq X] in
theorem inner_range (D : Course X) : D.inner ⊆ D.range := fun _ hq => ⟨hq.1, fun x => Ioo_subset_Icc_self (hq.2 x)⟩

omit [DecidableEq X] [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
/-- **The phase is smooth** in the inner part of the range. -/
theorem phase_smooth {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} (f : D.Free Λ C) (lev : ∀ x, Nonempty (S x)) (n : ℕ) : ContDiffOn ℝ n (phase Λ C D) D.inner := by
  have l : ∀ m, ContDiffOn ℝ n (fun q : X × Pair → ℝ => logs q m) D.inner := fun m => (logs_smooth m).mono fun _ hq => hq.1
  exact ContDiffOn.sum fun x _ => (((contDiffOn_const.mul (l _)).add (contDiffOn_const.mul (l _))).sub (contDiffOn_const.mul (l _))).sub
    (contDiffOn_const.mul ((action_smooth (going o f x (lev x).some) n).comp (l _) fun _ hq => hq.2 x))

/-- **The content of the wave is smooth** in the inner part of the range. -/
theorem carried_smooth {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} (f : D.Free Λ C) (α : (∀ x, S x) → ℂ) (n : ℕ) : ContDiffOn ℝ n (carried Λ C D α) D.inner := by
  have l : ∀ m, ContDiffOn ℝ n (fun q : X × Pair → ℝ => logs q m) D.inner := fun m => (logs_smooth m).mono fun _ hq => hq.1
  have re : ∀ {h : (X × Pair → ℝ) → ℝ}, ContDiffOn ℝ n h D.inner → ContDiffOn ℝ n (fun q => (h q : ℂ)) D.inner := fun hh => Complex.ofRealCLM.contDiff.comp_contDiffOn hh
  refine ContDiffOn.sum fun b _ => ?_
  have fac : ∀ x, ContDiffOn ℝ n (fun q : X × Pair → ℝ => (((√√(square Λ (C x) (D.σ x) (logs q (x, 2))))⁻¹ : ℝ) : ℂ) * Complex.exp (((-(D.s x * turned (square Λ (C x) (D.σ x)) (pace (C x) (b x)) (D.lo x) (logs q (x, 2))) : ℝ) : ℂ) * Complex.I)) D.inner := fun x => by
    have G := going o f x (b x)
    have p : ∀ q ∈ D.inner, 0 < square Λ (C x) (D.σ x) (logs q (x, 2)) := fun q hq => f.pos x _ (Ioo_subset_Icc_self (hq.2 x))
    refine ContDiffOn.mul (re ?_) (ContDiffOn.cexp ((re ?_).mul contDiffOn_const))
    · exact (((((G.sv n).comp_contDiffOn (l _)).sqrt fun q hq => (p q hq).ne').sqrt fun q hq => (Real.sqrt_pos.mpr (p q hq)).ne').inv fun q hq => (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (p q hq))).ne')
    · exact (contDiffOn_const.mul ((turned_smooth G n).comp (l _) fun _ hq => hq.2 x)).neg
  exact (((ContinuousLinearMap.id ℂ ℂ).smulRight (pure b : Content S)).restrictScalars ℝ).contDiff.comp_contDiffOn (contDiffOn_const.mul (contDiffOn_prod fun x _ => fac x))

/-- The slopes of the phase in the three logarithms of each place. -/
noncomputable def tilt (Λ : ℝ) (C : ∀ x, Site (S x)) (D : Course X) (q : X × Pair → ℝ) (m : X × Fin 3) : ℝ :=
  ![(D.σ m.1).1, (D.σ m.1).2, -(((D.σ m.1).1 + 2 * (D.σ m.1).2) / 3) - D.s m.1 * √(square Λ (C m.1) (D.σ m.1) (logs q (m.1, 2)))] m.2

/-- **The momentum of the wave**: the slopes of the phase. -/
noncomputable def momentum (Λ : ℝ) (C : ∀ x, Site (S x)) (D : Course X) (q : X × Pair → ℝ) (i : X × Pair) : ℝ := ∑ m, tilt Λ C D q m * lean q m i

omit [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
/-- The slope of the phase is the momentum. -/
theorem phase_slope {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} {q : X × Pair → ℝ} (hq : q ∈ U X) (i : X × Pair) : HasDerivAt (fun t : ℝ => phase Λ C D (q + t • along i)) (momentum Λ C D q i) 0 := by
  have h : ∀ x ∈ (Finset.univ : Finset X), HasDerivAt (fun t : ℝ => (D.σ x).1 * logs (q + t • along i) (x, 0) + (D.σ x).2 * logs (q + t • along i) (x, 1) - ((D.σ x).1 + 2 * (D.σ x).2) / 3 * logs (q + t • along i) (x, 2) - D.s x * action (square Λ (C x) (D.σ x)) (D.lo x) (logs (q + t • along i) (x, 2)))
      ((D.σ x).1 * lean q (x, 0) i + (D.σ x).2 * lean q (x, 1) i - ((D.σ x).1 + 2 * (D.σ x).2) / 3 * lean q (x, 2) i - D.s x * (√(square Λ (C x) (D.σ x) (logs q (x, 2))) * lean q (x, 2) i)) 0 := fun x _ => by
    have c : Continuous fun t => √(square Λ (C x) (D.σ x) t) := by
      have := ((o x).R 0).continuous
      unfold square
      fun_prop
    have a : HasDerivAt (action (square Λ (C x) (D.σ x)) (D.lo x)) (√(square Λ (C x) (D.σ x) (logs q (x, 2)))) (logs (q + (0 : ℝ) • along i) (x, 2)) := by
      rw [zero_smul, add_zero]
      exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
    exact ((((logs_slope hq (x, 0) i).const_mul _).add ((logs_slope hq (x, 1) i).const_mul _)).sub ((logs_slope hq (x, 2) i).const_mul _)).sub ((a.comp (0 : ℝ) (logs_slope hq (x, 2) i)).const_mul _)
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [momentum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Fin.sum_univ_three, tilt]
  ring

omit [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
/-- The slopes of the phase as `Contained` and `Anytime` write them. -/
theorem phase_hill {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} (f : D.Free Λ C) (lev : ∀ x, Nonempty (S x)) {q : X × Pair → ℝ} (hq : q ∈ D.inner) : hill (phase Λ C D) q = momentum Λ C D q := by
  funext i
  have d := (((phase_smooth o f lev 1).contDiffAt ((inner_open D).mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
  exact (line_slope d _).unique (phase_slope o hq.1 i)

omit [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
theorem momentum_form {Λ : ℝ} {C : ∀ x, Site (S x)} {D : Course X} {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (m : X × Fin 3) :
    ∑ i, ∑ j, dewitt x q i j * (lean q m i * momentum Λ C D q j) = if m.1 = x then (√(met q x).det)⁻¹ * ∑ l, c m.2 l * tilt Λ C D q (x, l) else 0 := by
  have e : ∑ i, ∑ j, dewitt x q i j * (lean q m i * momentum Λ C D q j) = ∑ m', tilt Λ C D q m' * ∑ i, ∑ j, dewitt x q i j * (lean q m i * lean q m' j) := by
    simp only [momentum, Finset.mul_sum]
    rw [to_front]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [logs_form hq]
  by_cases h : m.1 = x
  · simp only [h, true_and, if_true, Finset.mul_sum]
    rw [← only_here x]
    refine Finset.sum_congr rfl fun m' _ => ?_
    obtain ⟨y, l⟩ := m'
    by_cases h' : y = x
    · subst h'
      simp
      ring
    · simp [h']
  · simp [h]

/-- **The momentum of the wave satisfies Hamilton's rule at every place** (the equation of Hamilton and Jacobi). -/
theorem phase_rule {Λ : ℝ} {C : ∀ x, Site (S x)} {D : Course X} (f : D.Free Λ C) {q : X × Pair → ℝ} (hq : q ∈ D.range) (x : X) : (alone Λ C).rule (momentum Λ C D q) q x = 0 := by
  have a : ∑ i, ∑ j, dewitt x q i j * momentum Λ C D q i * momentum Λ C D q j = (√(met q x).det)⁻¹ * ∑ k, ∑ l, c k l * (tilt Λ C D q (x, k) * tilt Λ C D q (x, l)) := by
    have e : ∑ i, ∑ j, dewitt x q i j * momentum Λ C D q i * momentum Λ C D q j = ∑ m, tilt Λ C D q m * ∑ i, ∑ j, dewitt x q i j * (lean q m i * momentum Λ C D q j) := by
      conv_lhs => enter [2, i, 2, j]; rw [momentum, Finset.mul_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [to_front]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    simp only [momentum_form hq.1, Finset.mul_sum]
    rw [← only_here x]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨y, l⟩ := m
    by_cases h' : y = x
    · subst h'
      simp only [if_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [h']
  have d := det_pos hq.1 x
  have b := dewitt_sum x q (momentum Λ C D q)
  rw [a, form] at b
  have r := Real.sqrt_pos.mpr d
  have r2 := Real.mul_self_sqrt d.le
  have P2 := Real.mul_self_sqrt (f.pos x _ (hq.2 x)).le
  have s2 : D.s x * D.s x = 1 := by rcases f.way x with h | h <;> rw [h] <;> norm_num
  have rule : (alone Λ C).rule (momentum Λ C D q) q x = (√(met q x).det)⁻¹ * ((momat (momentum Λ C D q) x * met q x * momat (momentum Λ C D q) x * met q x).trace - (momat (momentum Λ C D q) x * met q x).trace * (momat (momentum Λ C D q) x * met q x).trace / 2)
      - √(met q x).det * ((C x).R (logs q (x, 2)) - 2 * Λ) := by
    rw [World.rule, sq]
    rfl
  rw [rule, ← b]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := c_is
  have v : square Λ (C x) (D.σ x) (logs q (x, 2)) = (D.σ x).1 ^ 2 / 3 + ((D.σ x).1 + 2 * (D.σ x).2) ^ 2 / 9 + 2 / 3 * ((met q x).det * (2 * Λ - (C x).R (logs q (x, 2)))) := by rw [square, logs_det, Real.exp_log d]
  simp only [Fin.sum_univ_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  simp only [tilt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  obtain ⟨P, hP⟩ : ∃ P, P = √(square Λ (C x) (D.σ x) (logs q (x, 2))) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = √(met q x).det := ⟨_, rfl⟩
  rw [← hP, v, ← r2, ← hg] at P2
  rw [← hP, ← hg]
  rw [← hg] at r
  field_simp
  linear_combination (-9 * D.s x * D.s x) * P2 - 9 * ((D.σ x).1 ^ 2 / 3 + ((D.σ x).1 + 2 * (D.σ x).2) ^ 2 / 9 + 2 / 3 * (g * g * (2 * Λ - (C x).R (logs q (x, 2))))) * s2

/-- The speed of the metric for a lapse at each place. The shift does nothing here, because the momentum rules are left out. -/
theorem alone_speed (Λ : ℝ) (C : ∀ x, Site (S x)) (N : X → (X × Pair → ℝ) → ℝ) (Sh : X × Fin 3 → (X × Pair → ℝ) → ℝ) (p q : X × Pair → ℝ) (i : X × Pair) :
    speed ((alone Λ C).law N Sh) p q i = ∑ x, 2 * N x q * ∑ j, dewitt x q i j * p j := by
  simp only [speed, World.law, total, times, World.laws, weak, alone, both, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The logarithms along a curve. -/
theorem logs_along {q₀ : ℝ → X × Pair → ℝ} {v : X × Pair → ℝ} {t : ℝ} (hq : q₀ t ∈ U X) (d : ∀ i, HasDerivAt (fun t => q₀ t i) (v i) t) (m : X × Fin 3) : HasDerivAt (fun t => logs (q₀ t) m) (∑ i, lean (q₀ t) m i * v i) t := by
  have s := (((logs_smooth (m := 1) m).contDiffAt (U_open.mem_nhds hq)).differentiableAt le_rfl).hasFDerivAt
  have a : ∀ i, fderiv ℝ (fun q => logs q m) (q₀ t) (along i) = lean (q₀ t) m i := fun i => (line_slope s _).unique (logs_slope hq m i)
  refine (s.comp_hasDerivAt t (slope_all_parts d)).congr_deriv ?_
  have v' : v = ∑ i, v i • along i := by
    funext k
    simp [along, Pi.single_apply]
  conv_lhs => rw [v']
  simp only [map_sum, map_smul, a, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Along the histories of the wave the content at each place gets older by its own lapse.** Let the metric move with the speed that Hamilton's equations give for the lapse `N` and the momentum of the wave. Then the phase that `carried` has in the levels `b` changes with the rate `-∑ x, N x * (energy of the level b x at the place x)`. -/
theorem carried_ages {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} (f : D.Free Λ C) (N : X → (X × Pair → ℝ) → ℝ) (Sh : X × Fin 3 → (X × Pair → ℝ) → ℝ) {q₀ : ℝ → X × Pair → ℝ} {t : ℝ} (hq : q₀ t ∈ D.range)
    (d : ∀ i, HasDerivAt (fun t => q₀ t i) (speed ((alone Λ C).law N Sh) (momentum Λ C D (q₀ t)) (q₀ t) i) t) (b : ∀ x, S x) :
    HasDerivAt (fun t => ∑ x, -(D.s x * turned (square Λ (C x) (D.σ x)) (pace (C x) (b x)) (D.lo x) (logs (q₀ t) (x, 2)))) (-∑ x, N x (q₀ t) * (C x).level (b x) (logs (q₀ t) (x, 2))) t := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun x _ => ?_
  have l := logs_along hq.1 d (x, 2)
  have e : ∑ i, lean (q₀ t) (x, 2) i * speed ((alone Λ C).law N Sh) (momentum Λ C D (q₀ t)) (q₀ t) i = 2 * N x (q₀ t) * ((√(met (q₀ t) x).det)⁻¹ * ∑ l, c 2 l * tilt Λ C D (q₀ t) (x, l)) := by
    have e' : ∑ i, lean (q₀ t) (x, 2) i * speed ((alone Λ C).law N Sh) (momentum Λ C D (q₀ t)) (q₀ t) i = ∑ x', 2 * N x' (q₀ t) * ∑ i, ∑ j, dewitt x' (q₀ t) i j * (lean (q₀ t) (x, 2) i * momentum Λ C D (q₀ t) j) := by
      simp only [alone_speed, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e']
    simp only [momentum_form hq.1]
    simp
  rw [e] at l
  have T := (turned_moves (going o f x (b x)) (hq.2 x)).comp t l
  refine (T.const_mul (D.s x)).neg.congr_deriv ?_
  have s2 : D.s x * D.s x = 1 := by rcases f.way x with h | h <;> rw [h] <;> norm_num
  have P0 := Real.sqrt_pos.mpr (f.pos x _ (hq.2 x))
  have g0 := Real.sqrt_pos.mpr (det_pos hq.1 x)
  obtain ⟨-, -, -, -, -, -, h20, h21, h22⟩ := c_is
  simp only [Fin.sum_univ_three, h20, h21, h22, pace, tilt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have ex : Real.exp (logs (q₀ t) (x, 2) / 2) = √(met (q₀ t) x).det := by rw [logs_det, Real.exp_half, Real.exp_log (det_pos hq.1 x)]
  rw [ex]
  obtain ⟨P, hP⟩ : ∃ P, P = √(square Λ (C x) (D.σ x) (logs (q₀ t) (x, 2))) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = √(met (q₀ t) x).det := ⟨_, rfl⟩
  rw [← hP] at P0 ⊢
  rw [← hg] at g0 ⊢
  field_simp
  linear_combination (-3 * P * N x (q₀ t) * (C x).level (b x) (logs (q₀ t) (x, 2))) * s2
end

section
/-! ### Part K. Which order of the factors this is -/

/-- How `piece` changes with the metric. -/
noncomputable def piece₂ (g v M : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : ℝ :=
  ((∑ i, ∑ j, v b i * M i j * g j a) + ∑ i, ∑ j, g b i * M i j * v j a) - ((∑ i, ∑ j, M i j * v j i) * g b a + (∑ i, ∑ j, M i j * g j i) * v b a) / 2

theorem piece_slope (u v : Pair → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : HasDerivAt (fun t : ℝ => piece (sym (u + t • v)) M a b) (piece₂ (sym u) (sym v) M a b) 0 := by
  refine poly (piece (sym u) M a b) _ (piece (sym v) M a b) 0 fun t => ?_
  have e : ∀ a b, sym (u + t • v) a b = sym u a b + t * sym v a b := fun a b => rfl
  simp only [piece, piece₂, e, Fin.sum_univ_three]
  ring

/-- One unit of momentum takes the mean of two entries of a matrix. -/
theorem unit_mean (P : Pair) (N : Fin 3 → Fin 3 → ℝ) : ∑ a, ∑ b, unit P a b * N a b = (N P.1.1 P.1.2 + N P.1.2 P.1.1) / 2 := by
  have h := unit_takes P (fun a b => (N a b + N b a) / 2) fun a b => by beta_reduce; rw [add_comm]
  beta_reduce at h
  rw [← h]
  have e : ∀ a b, unit P a b = unit P b a := fun a b => by rw [unit_entry, unit_entry, Placegravity.pair_comm a b]; simp only [eq_comm]
  simp only [Fin.sum_univ_three]
  rw [e 1 0, e 2 0, e 2 1]
  ring

theorem piece₂_unit (g v : Matrix (Fin 3) (Fin 3) ℝ) (P : Pair) (a b : Fin 3) : piece₂ g v (unit P) a b = ((v b P.1.1 * g P.1.2 a + v b P.1.2 * g P.1.1 a) / 2 + (g b P.1.1 * v P.1.2 a + g b P.1.2 * v P.1.1 a) / 2)
    - ((v P.1.2 P.1.1 + v P.1.1 P.1.2) / 2 * g b a + (g P.1.2 P.1.1 + g P.1.1 P.1.2) / 2 * v b a) / 2 := by
  have e : ∀ (g v : Matrix (Fin 3) (Fin 3) ℝ), ∑ i, ∑ j, v b i * unit P i j * g j a = (v b P.1.1 * g P.1.2 a + v b P.1.2 * g P.1.1 a) / 2 := fun g v => by
    rw [← unit_mean P fun i j => v b i * g j a]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [piece₂, e, e, unit_mean P fun i j => v j i, unit_mean P fun i j => g j i]

/-- The entries of one unit of the metric. -/
theorem sym_unit (P : Pair) (a b : Fin 3) : sym (Pi.single P 1) a b = if pair a b = P then 1 else 0 := by rw [sym_apply, Pi.single_apply]

theorem ends : ((pair 0 0).1.1 = 0 ∧ (pair 0 0).1.2 = 0) ∧ ((pair 0 1).1.1 = 0 ∧ (pair 0 1).1.2 = 1) ∧ ((pair 0 2).1.1 = 0 ∧ (pair 0 2).1.2 = 2) ∧ ((pair 1 1).1.1 = 1 ∧ (pair 1 1).1.2 = 1) ∧ ((pair 1 2).1.1 = 1 ∧ (pair 1 2).1.2 = 2) ∧ (pair 2 2).1.1 = 2 ∧ (pair 2 2).1.2 = 2 := by decide

theorem piece₂_sum (u : Pair → ℝ) (P : Pair) : ∑ P' : Pair, piece₂ (sym u) (sym (Pi.single P' 1)) (unit P) P'.1.1 P'.1.2 = u P / 2 := by
  simp only [piece₂_unit, sym_unit]
  have e1 := Placegravity.pair_comm 1 0
  have e2 := Placegravity.pair_comm 2 0
  have e3 := Placegravity.pair_comm 2 1
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨f1, f2⟩, g1, g2⟩ := ends
  rw [pairs_sum]
  have all : P = pair 0 0 ∨ P = pair 0 1 ∨ P = pair 0 2 ∨ P = pair 1 1 ∨ P = pair 1 2 ∨ P = pair 2 2 := by revert P; decide
  rcases all with h | h | h | h | h | h <;> subst h <;>
  · simp (decide := true) only [a1, a2, b1, b2, c1, c2, d1, d2, f1, f2, g1, g2, if_true, if_false, sym_apply, e1, e2, e3]
    ring
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The weight `1 / (Δ₁ Δ₂ √Δ₃)` at the place `x`, with the three leading minors `Δ` of the metric. -/
noncomputable def density (x : X) (q : X × Pair → ℝ) : ℝ := Real.exp (-(logs q (x, 0) + logs q (x, 1) + logs q (x, 2) / 2))

theorem unit_even (P : Pair) (a b : Fin 3) : unit P a b = unit P b a := by
  rw [unit_entry, unit_entry, Placegravity.pair_comm a b]
  simp only [eq_comm]

/-- One row of DeWitt's metric on the slopes of the logarithm of the determinant. -/
theorem row_det {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (P : Pair) : ∑ j, dewitt x q (x, P) j * lean q (x, 2) j = -((√(met q x).det)⁻¹ * (q (x, P) / 2)) := by
  have n := (minor_pos hq x 2).ne'
  have t : (unit P * sym (here q x)).trace = q (x, P) := by
    have := unit_takes P (sym (here q x)) (sym_even _)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [sym_even (here q x) b a]).trans (this.trans ?_)
    obtain ⟨⟨a, b⟩, h⟩ := P
    show q (x, pair a b) = _
    congr 2
    exact Subtype.ext (Prod.ext (min_eq_left h) (max_eq_right h))
  have g : grad (here q x) 2 * sym (here q x) = minor (here q x) 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [grad_met]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have f : form (sym (here q x)) (unit P) (grad (here q x) 2) = (√(met q x).det)⁻¹ * (-(minor (here q x) 2 * (q (x, P) / 2))) := by
    rw [form_diag, g, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, t, Matrix.trace_one, met_here]
    simp only [smul_eq_mul, Fintype.card_fin]
    push_cast
    ring
  rw [here_row, if_pos rfl]
  have r := six_row (sym (here q x)) P (back (grad (here q x) 2))
  rw [mom_back _ (grad_even _ _), f] at r
  simp only [lean, if_true, mul_div_assoc', ← Finset.sum_div, met_here]
  rw [r, met_here]
  field_simp

omit [Fintype X] in
/-- The slopes of DeWitt's metric of the place `x`, each along its own second index, for an index at the place `x`. -/
theorem dewitt_slope {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (P : Pair) (j : X × Pair) : HasDerivAt (fun t : ℝ => dewitt x (q + t • along j) (x, P) j)
    (dewitt x q (x, P) j * -(lean q (x, 2) j / 2) + if j.1 = x then (√(met q x).det)⁻¹ * piece₂ (sym (here q x)) (sym (Pi.single j.2 1)) (unit P) j.2.1.1 j.2.1.2 else 0) 0 := by
  obtain ⟨y, P'⟩ := j
  by_cases h : y = x
  · subst h
    have n := minor_pos hq y 2
    have r0 := Real.sqrt_pos.mpr n
    have m := minor_slope (here q y) (Pi.single P' 1) 2
    rw [one_back] at m
    have m0 : minor (here q y + (0 : ℝ) • (Pi.single P' 1 : Pair → ℝ)) 2 = minor (here q y) 2 := by rw [zero_smul, add_zero]
    have s := ((m.sqrt (by rw [m0]; exact n.ne')).inv (by rw [m0]; exact r0.ne')).mul (piece_slope (here q y) (Pi.single P' 1) (unit P) P'.1.1 P'.1.2)
    have e : ∀ t : ℝ, dewitt y (q + t • along (y, P')) (y, P) (y, P') = (√(minor (here q y + t • (Pi.single P' 1 : Pair → ℝ)) 2))⁻¹ * piece (sym (here q y + t • (Pi.single P' 1 : Pair → ℝ))) (unit P) P'.1.1 P'.1.2 := fun t => by
      have a := here_along q (y, P') y t
      rw [if_pos rfl] at a
      rw [dewitt, if_pos ⟨rfl, rfl⟩, met_here, a, six, form_unit _ _ (unit_even P)]
      rfl
    have e0 := e 0
    rw [zero_smul, zero_smul, add_zero, add_zero] at e0
    simp only [e]
    refine s.congr_deriv ?_
    rw [e0]
    simp only [lean, if_true, zero_smul, add_zero, Pi.inv_apply]
    have d : (met q y).det = minor (here q y) 2 := rfl
    have r2 := Real.sq_sqrt n.le
    rw [d]
    obtain ⟨g, hg⟩ : ∃ g, g = √(minor (here q y) 2) := ⟨_, rfl⟩
    rw [← hg] at r0 r2 ⊢
    rw [← r2]
    field_simp
    try ring
  · have z : ∀ q : X × Pair → ℝ, dewitt x q (x, P) (y, P') = 0 := fun q => by rw [dewitt, if_neg fun h' => h h'.2]
    simp only [z, h, if_false, zero_mul, add_zero]
    exact hasDerivAt_const _ _

/-- **The chosen order of the factors.** With the weight `ρ = 1 / (Δ₁ Δ₂ √Δ₃)` the terms with slopes in the equation of the place `x` are `(1/ρ) ∑ ∂ᵢ (ρ G i j ∂ⱼ Ψ)`. -/
theorem order_is {q : X × Pair → ℝ} (hq : q ∈ U X) (x : X) (i : X × Pair) : order x q i = (density x q)⁻¹ * ∑ j, fderiv ℝ (fun q => density x q * dewitt x q i j) q (along j) := by
  have ρ0 : density x q ≠ 0 := (Real.exp_pos _).ne'
  have sρ : ContDiffOn ℝ 1 (density x) (U X) := (((logs_smooth _).add (logs_smooth _)).add ((logs_smooth _).div_const 2)).neg.exp
  have s : ∀ j, fderiv ℝ (fun q => density x q * dewitt x q i j) q (along j) = deriv (fun t : ℝ => density x (q + t • along j) * dewitt x (q + t • along j) i j) 0 := fun j =>
    (line_slope (((sρ.mul (dewitt_smooth x i j)).contDiffAt (U_open.mem_nhds hq)).differentiableAt le_rfl).hasFDerivAt (along j)).deriv.symm
  simp only [s]
  obtain ⟨y, P⟩ := i
  by_cases h : y = x
  · subst h
    have d : ∀ j, deriv (fun t : ℝ => density y (q + t • along j) * dewitt y (q + t • along j) (y, P) j) 0 = density y q * (-(dewitt y q (y, P) j * (lean q (y, 0) j + lean q (y, 1) j + 2 * lean q (y, 2) j)) + (dewitt y q (y, P) j * lean q (y, 2) j
        + if j.1 = y then (√(met q y).det)⁻¹ * piece₂ (sym (here q y)) (sym (Pi.single j.2 1)) (unit P) j.2.1.1 j.2.1.2 else 0)) := fun j => by
      have a := (((logs_slope hq (y, 0) j).add (logs_slope hq (y, 1) j)).add ((logs_slope hq (y, 2) j).div_const 2)).neg.exp
      have := (a.mul (dewitt_slope hq y P j)).deriv
      refine Eq.trans this ?_
      simp only [Pi.neg_apply, Pi.add_apply, zero_smul, add_zero, density]
      ring
    have z : ∑ j : X × Pair, (if j.1 = y then (√(met q y).det)⁻¹ * piece₂ (sym (here q y)) (sym (Pi.single j.2 1)) (unit P) j.2.1.1 j.2.1.2 else 0) = (√(met q y).det)⁻¹ * (q (y, P) / 2) := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single y fun y' hy => by simp [hy]]
      simp only [if_true]
      rw [← Finset.mul_sum, piece₂_sum]
      rfl
    rw [Finset.sum_congr rfl fun j _ => d j, ← Finset.mul_sum, inv_mul_cancel_left₀ ρ0, Finset.sum_add_distrib, Finset.sum_add_distrib, row_det hq, z, neg_add_cancel, add_zero, order, Finset.sum_neg_distrib]
  · have z : ∀ (q : X × Pair → ℝ) j, dewitt x q (y, P) j = 0 := fun q j => by rw [dewitt, if_neg fun h' => h h'.1]
    simp [order, z]
end

#print axioms grad_even
#print axioms c_is
#print axioms pairs_sum
#print axioms grad_met
#print axioms form_grad
#print axioms grad₂_even
#print axioms poly
#print axioms back_sum
#print axioms minor_slope
#print axioms grad_slope
#print axioms back_slope
#print axioms form_diag
#print axioms unit_entry
#print axioms trace_entries
#print axioms unit_takes
#print axioms piece_even
#print axioms form_unit
#print axioms form_grad₂
#print axioms met_here
#print axioms minor_pos
#print axioms logs_det
#print axioms here_along
#print axioms one_back
#print axioms logs_slope
#print axioms lean_slope
#print axioms here_row
#print axioms logs_form
#print axioms logs_form₂
#print axioms minor_smooth
#print axioms grad_smooth
#print axioms grad₂_smooth
#print axioms logs_smooth
#print axioms lean_smooth
#print axioms lean₂_smooth
#print axioms order_smooth
#print axioms order_logs
#print axioms part_smooth
#print axioms slope_all_parts
#print axioms chain
#print axioms state_slope
#print axioms state_slope₂
#print axioms logs_cont
#print axioms along₁_cont
#print axioms along₂_cont
#print axioms only_here
#print axioms to_front
#print axioms logs_two
#print axioms logs_one
#print axioms logs_all
#print axioms levels_pure
#print axioms eval_sum
#print axioms levels_at
#print axioms levels_self
#print axioms alone_good
#print axioms obeyed_of_logs
#print axioms prod_slope
#print axioms prod_smooth
#print axioms sums_smooth
#print axioms part_sums
#print axioms prod_split
#print axioms rest_update
#print axioms drift_moves
#print axioms radial_of
#print axioms one_place
#print axioms quick_moves
#print axioms quick_smooth
#print axioms state_is
#print axioms radial_smooth
#print axioms three_moves
#print axioms three₁_moves
#print axioms three_smooth
#print axioms three_equation
#print axioms state_obeys
#print axioms logs_onto
#print axioms quick_add
#print axioms quick_zero
#print axioms quick_ne
#print axioms sound_ne
#print axioms state_at
#print axioms state_ne
#print axioms there_are
#print axioms action_moves
#print axioms turned_moves
#print axioms root_at
#print axioms deriv_at
#print axioms bounded
#print axioms calm
#print axioms goes_one
#print axioms conj_moves
#print axioms goes_way
#print axioms action_smooth
#print axioms turned_smooth
#print axioms prod_near
#print axioms free_if
#print axioms going
#print axioms factor_near
#print axioms single_is
#print axioms wave_is
#print axioms norm_pure
#print axioms rim_norm
#print axioms wave_fits
#print axioms carried_at
#print axioms carried_ne
#print axioms line_slope
#print axioms inner_open
#print axioms inner_range
#print axioms phase_smooth
#print axioms carried_smooth
#print axioms phase_slope
#print axioms phase_hill
#print axioms momentum_form
#print axioms phase_rule
#print axioms alone_speed
#print axioms logs_along
#print axioms carried_ages
#print axioms piece_slope
#print axioms unit_mean
#print axioms piece₂_unit
#print axioms sym_unit
#print axioms ends
#print axioms piece₂_sum
#print axioms unit_even
#print axioms row_det
#print axioms dewitt_slope
#print axioms order_is
end Localgravity
