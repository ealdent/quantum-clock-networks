import Weaklight
import Zeroenergy

/- **Weak quanta and a field that keeps its size, in a closed universe whose whole energy is zero.** The solutions of `Weaklight` are put into a universe with a size, as in `Zeroenergy` (`weak_universe`). The size has one sharp level. The light is found there as before, and the matter that belongs to it is the same matter at this size (`Zeroenergy.seen_floor`). A change of the state of the matter is as large as before (`step_floor`). -/
namespace Weakuniverse
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
open Waveclocks (Field energy beside)
open Portrait (area)
open Cutstates Pairsums Lightforce Forcestates Weaklight Zeroenergy
open Asklight (acts seen push)
open Lightclock (Timeless)
open Populated (sizes does)
open Anymatter (floor floors floor_does floor_back)
open Strongstate (later)
open Friedmann (step step_at)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem floor_inner (m : ℕ) (v w : W) : ⟪floor m v, floor m w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [(floors (fun _ => LinearIsometryEquiv.refl ℂ W) 0).apart, if_pos rfl]

/-- The matter is found again. -/
theorem floor_undo (m : ℕ) (w : W) : adjoint (floor m) (floor m w) = w :=
  ext_inner_left ℂ fun v => by rw [adjoint_inner_right, floor_inner]

/-- **An operator of the matter has the same norm in the universe**, if it acts at one size only. -/
theorem lift_norm (m : ℕ) (T : W →L[ℂ] W) : ‖floor m ∘L T ∘L adjoint (floor m)‖ = ‖T‖ := by
  have one : ‖floor (Q := W) m‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun w => by rw [floor_norm, one_mul]
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x => ?_) (opNorm_le_bound _ (norm_nonneg _) fun w => ?_)
  · have a := le_opNorm (adjoint (floor (Q := W) m)) x
    rw [LinearIsometryEquiv.norm_map] at a
    rw [comp_apply, comp_apply, floor_norm]
    refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (a.trans ?_) (norm_nonneg _))
    exact mul_le_of_le_one_left (norm_nonneg _) one
  · have a := le_opNorm (floor m ∘L T ∘L adjoint (floor m)) (floor m w)
    rwa [comp_apply, comp_apply, floor_undo, floor_norm, floor_norm] at a

theorem step_lift (m : ℕ) (a b : W) : step (floor m a) (floor m b) = floor m ∘L step a b ∘L adjoint (floor m) := by
  ext1 x
  rw [comp_apply, comp_apply, step_at, step_at, adjoint_inner_right, map_smul]

/-- **A change of the state of the matter is as large in the universe as without it.** The state is given by the operator `step a a`, which does not notice a common phase. -/
theorem step_floor (m : ℕ) (a b : W) : ‖step (floor m a) (floor m a) - step (floor m b) (floor m b)‖ = ‖step a a - step b b‖ := by
  rw [← lift_norm m (step a a - step b b), step_lift, step_lift, sub_comp, comp_sub]

variable {κ : Type*} [Fintype κ] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {Φ : (κ →₀ ℕ) → W}

/-- The force on the matter is the same at every size. -/
theorem push_floor (m : ℕ) (z : κ → ℂ) (w : W) : push (does A) z (floor m w) = floor m (push A z w) := by
  simp only [push, sum_apply, add_apply, smul_apply, map_sum, map_add, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [floor_back, does, floor_does]

omit [Fintype κ] [CompleteSpace W] in
theorem does_smul (c : κ → ℂ) (d : W →L[ℂ] W) : does (fun k => c k • d) = fun k => c k • beside (κ := Unit) d :=
  funext fun k => Atomlight.beside_smul (c k) d

omit [Fintype κ] in
theorem quanta_floor (m : ℕ) (k : κ) : quanta (fun n => floor m (Φ n)) k = quanta Φ k := by simp only [quanta, floor_norm]

theorem steady_floor [DecidableEq κ] {r : κ → ℝ} {l N m M : ℝ} (s : Steady r l N m M Φ) (i : ℕ) : Steady r l N m M fun n => floor i (Φ n) := by
  have sq := s.one.summable
  refine ⟨?_, ?_, fun p => ?_, fun k => ?_, ?_, ?_, ?_⟩
  · simpa only [floor_norm] using s.one
  · simpa only [Pairsums.len, floor_norm] using s.len
  · simpa only [Upto, floor_norm] using s.tame p
  · rw [quanta_floor]; exact s.few k
  · simpa only [seen_floor sq, floor_norm] using s.low
  · simpa only [seen_floor sq, floor_norm] using s.adds
  · simpa only [seen_floor sq, floor_norm] using s.high

/-- **A closed universe with no energy as a whole, with weak quanta and a field that keeps its size.** The waves, the matter and the interaction are as in `Weaklight.weak_light`. The numbers `N`, `m`, `M` and `l₀` do not depend on the strength `l` of single quanta. For every `l` with `0 < l ≤ l₀` there is a solution `Φ` of light and matter with the energy `E`, a level `i` of the size and a constant energy `e = 2 i - E` of the matter with `|e| ≤ 1`. The states `floor i (Φ n)` of matter and size solve the equation without time with the energy zero. Both solutions are as in `Steady`, with the same numbers. -/
theorem weak_universe [DecidableEq κ] [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (d : W →L[ℂ] W) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ N m M l₀ : ℝ, 0 < N ∧ 0 < m ∧ 0 < M ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W) (i : ℕ) (e : ℝ), 0 ≤ E ∧ e = 2 * i - E ∧ |e| ≤ 1 ∧ Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ ∧ Steady (fun k => l * ρ k) l N m M Φ ∧ Timeless f (sizes (later e R)) (fun k => ((l * ρ k : ℝ) : ℂ) • beside (κ := Unit) d) 0 (fun n => floor i (Φ n)) ∧ Steady (fun k => l * ρ k) l N m M fun n => floor i (Φ n) := by
  obtain ⟨N, m, M, l₀, N0, m0, M0, l0, all⟩ := weak_states pos diff cont group d ρ some
  refine ⟨N, m, M, l₀, N0, m0, M0, l0, fun l lp small => ?_⟩
  obtain ⟨E, Φ, E0, true_, s⟩ := all l lp small
  obtain ⟨i, e, fits, near⟩ := size_fits E0
  have a := none_left true_ fits
  rw [does_smul] at a
  exact ⟨E, Φ, i, e, E0, fits, near, true_, s, a, steady_floor s i⟩

#print axioms floor_inner
#print axioms floor_undo
#print axioms lift_norm
#print axioms step_lift
#print axioms step_floor
#print axioms push_floor
#print axioms does_smul
#print axioms quanta_floor
#print axioms steady_floor
#print axioms weak_universe
end Weakuniverse
