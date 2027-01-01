import Windowlaw

/- **Time in closed universes in which size and matter act on each other.** The whole energy is zero, the size has a window of `C + 1` neighbouring levels, and in the window any fixed energy `B` acts between size and matter. `B` can change the size and the matter at the same time. The light acts on the matter only. If no state in the window is left alone both by the energy of the window and by the quantity `d` of the matter on which the light acts, then the light shows a time, and size and matter together are changed (`time_with_size`). -/
namespace Windowtime
open MeasureTheory ContinuousLinearMap
open Waveclocks (Field beside)
open Portrait (area)
open Asklight (seen)
open Lightclock (Timeless turned)
open Inlight (Evolves)
open Populated (sizes)
open Strongstate (later later_cont later_at)
open Pairsums Lightforce Onedipole Lawmoves Weaklight Zeroenergy Timeandchange Litbody Drifting Bodycourse
open Sizewindow Windowlaw

universe u

variable {κ : Type u} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {C : ℕ} {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem win_more [Nontrivial W] : Nontrivial (Win C W) := by
  obtain ⟨w, w0⟩ := exists_ne (0 : W)
  exact ⟨WithLp.toLp 2 fun _ => w, 0, fun e => w0 (congrArg (fun v : Win C W => v 0) e)⟩

omit [CompleteSpace W] in
theorem mat_one_le (d : W →L[ℂ] W) : ‖mat (C := C) 1 d‖ ≤ ‖d‖ := opNorm_le_bound _ (norm_nonneg _) fun v => by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, win_norm, win_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mat_one, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (d.le_opNorm _) 2

/-- A smaller quantity gives a smaller strength. -/
theorem sums_mono {κ : Type*} [Fintype κ] (ρ : κ → ℝ) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) : √(∑ k, (ρ k * a) ^ 2) ≤ √(∑ k, (ρ k * b) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => by
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 ab 2) (sq_nonneg _))

/-- **The universe around the window.** For every solution `Φ` in the window with the energy `E ≥ 0` there are a level `i`, a constant energy `e` of size at most one and a law `P` of size and matter with the energy `moved i B` between them, so that `into i (Φ n)` solves the equation without time with the energy zero. -/
theorem whole_place (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) {B : Win C W →L[ℂ] Win C W} (symB : adjoint B = B) {Q : ℝ → Win C W ≃ₗᵢ[ℂ] Win C W} (groupQ : ∀ s t w, Q (s + t) w = Q s (Q t w)) (hQ : ∀ w t, HasDerivAt (fun t => (Q t).symm w) (Complex.I • (Q t).symm (whole h B w)) t) {E : ℝ} (E0 : 0 ≤ E) :
    ∃ (i : ℕ) (e : ℝ) (P : ℝ → Field Unit W ≃ₗᵢ[ℂ] Field Unit W), e = 2 * i - E ∧ |e| ≤ 1 ∧ Evolves (sizes (later e R)) P (fun _ => moved i B) ∧ (∀ x, Continuous fun t => P t x) ∧ (∀ x, P 0 x = x) ∧ (∀ v t, P t (into i v) = OneTime.turn ((2 * i - e) * t) • into i (Q t v)) ∧ ∀ (c : κ → ℂ) (d : W →L[ℂ] W) (Φ : (κ →₀ ℕ) → Win C W), Timeless f Q (fun k => c k • mat 1 d) E Φ → Timeless f P (fun k => c k • beside d) 0 fun n => into i (Φ n) := by
  obtain ⟨i, e, fits, small⟩ := size_fits E0
  obtain ⟨P, hP, contP, -⟩ := Lawstands.fixed_law (Lawstands.field_cont (f := fun _ : Unit => (-2 : ℝ)) (later_cont cont e)) (moved_sym i symB)
  have zero : ∀ w, R 0 w = w := fun w => (R 0).injective (by rw [← group, add_zero])
  have zeroQ : ∀ w, Q 0 w = w := fun w => (Q 0).injective (by rw [← groupQ, add_zero])
  have a := agree group hh zeroQ (Reallight.forward groupQ hQ) hP
  exact ⟨i, e, P, fits, small, hP, contP, fun x => (hP.start x).trans (Alwaysmoves.law_start (fun w => by rw [later_at, zero]; simp [OneTime.turn]) x), a, fun c d Φ true_ => placed a true_ fits⟩

/-- If the state of size and matter in the universe hardly changes, then the state in the window hardly changes. -/
theorem still_into {Φ : (κ →₀ ℕ) → Win C W} (adds : Summable fun n => ‖Φ n‖ ^ 2) (i : ℕ) {T y : ℝ} (still : Hardly (area κ) (turned f) (seen fun n => into i (Φ n)) T y) : Hardly (area κ) (turned f) (seen Φ) T y := fun u u0 uT => (still u u0 uT).mono fun z => by
  unfold gone own
  rw [seen_into adds, seen_into adds, step_into]

/-- **Time in a closed universe in which size and matter act on each other.** There are finitely many waves with pairwise different frequencies. The matter has finitely many levels, the energy `h` and the law `R` that belongs to it. The size has a window of `C + 1` neighbouring levels, and `B` is any fixed energy between size and matter in the window. The light acts on the quantity `d` of the matter only. No state in the window is left alone both by the energy `whole h B` and by `d` (`apart`). Then there are numbers `y`, `T`, `G` and `l₀`, so that for every strength `l` of single quanta up to `l₀` there is a closed universe: the window is at some level `i`, `P` is the law of size and matter with the energy `moved i B` between them, and the state `Ψ` of the whole solves "energy times state = zero". In it the light shows a time for size and matter together. They follow Schrödinger's equation with an error that goes to zero with `l`, and in the time `T` they are changed by the fixed amount `y`. -/
theorem time_with_size [DecidableEq κ] [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) {B : Win C W →L[ℂ] Win C W} (symB : adjoint B = B) (apart : Apart (whole h B) (mat 1 d)) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ y T G l₀ : ℝ, 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (i : ℕ) (e : ℝ) (P : ℝ → Field Unit W ≃ₗᵢ[ℂ] Field Unit W) (Ψ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ Evolves (sizes (later e R)) P (fun _ => moved i B) ∧ (∀ n, ∃ v : Win C W, Ψ n = into i v) ∧ Shown f P (beside d) (fun k => l * ρ k) 0 Ψ (l * G) T y := by
  haveI := win_more (C := C) (W := W)
  obtain ⟨Q, contQ, groupQ, hQ⟩ := Atomintime.has_law (whole_sym (self_energy cont group hh) symB)
  have symd : adjoint (mat (C := C) 1 d) = mat 1 d := mat_sym Matrix.conjTranspose_one sym
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, states⟩ := weak_states pos diff contQ groupQ (mat 1 d) ρ some
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff groupQ hQ (whole_sym (self_energy cont group hh) symB) symd apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) l₀0
  refine ⟨y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, E0, true_, st⟩ := states l l0 e1
  obtain ⟨i, e, P, -, small, hP, contP, startP, -, put⟩ := whole_place (κ := κ) (f := f) cont group hh symB groupQ hQ E0
  refine ⟨i, e, P, fun n => into i (Φ n), small, hP, fun n => ⟨Φ n, rfl⟩, ?_⟩
  have sym' : adjoint (beside (κ := Unit) d) = beside d := by rw [Atomlight.beside_star, sym]
  have less := (mul_le_mul_of_nonneg_left (sums_mono ρ (opNorm_nonneg _) (mat_one_le (C := C) d)) l0.le).trans e3
  have moves := change l l0 e2 less E Φ true_ st
  exact shown contP startP sym' (by simpa only [into_norm] using st.one) (put _ d Φ true_) (mul_nonneg l0.le (Real.sqrt_nonneg _)) (single_le l ρ (Atomlight.beside_norm d)) y0 (fun still => moves (still_into st.one.summable i still)) e4

#print axioms win_more
#print axioms mat_one_le
#print axioms sums_mono
#print axioms whole_place
#print axioms still_into
#print axioms time_with_size
end Windowtime
