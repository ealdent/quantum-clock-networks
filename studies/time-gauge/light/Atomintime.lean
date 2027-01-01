import Timeandchange
import Atomalways
import Evenatom

/- **The conditions can be met: an atom with two levels and any waves.** The levels of the atom are `ω` apart, with `ω` not zero, and the light acts by the dipole of the atom. Any finite number of waves is allowed, if their frequencies are positive and pairwise different and the atom couples to at least one of them. Then all conditions of `Timeandchange.time_in_universe` hold (`atom_time`). So there are closed universes with the energy zero in which nothing changes as a whole, and in which the atom follows Schrödinger's equation in the time that the light shows, as exactly as one likes, and is changed by it. -/
namespace Atomintime
open ContinuousLinearMap
open OneTime (turn)
open Waveclocks (Field beside)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Inlight (Evolves)
open Populated (sizes)
open Anymatter (floor)
open Strongstate (later)
open Onedipole (Apart)
open Timeandchange

universe u

section matter
variable {κ : Type u} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **As exactly as one likes.** The error of Schrödinger's equation in the time `T` can be made smaller than any `δ`. The change `y` in the time `T` stays. -/
theorem exact_time [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ y T : ℝ, 0 < y ∧ 0 < T ∧ ∀ δ, 0 < δ → ∃ (l g e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit W), 0 < l ∧ 0 ≤ g ∧ g * T ≤ δ ∧ |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside d) (fun k => l * ρ k) 0 Ψ g T y := by
  obtain ⟨y, T, G, l₀, y0, T0, G0, l₀0, all⟩ := time_in_universe pos diff cont group hh sym apart ρ some
  refine ⟨y, T, y0, T0, fun δ δ0 => ?_⟩
  have a : 0 < δ / ((G + 1) * T) := by positivity
  have l0 := lt_min l₀0 a
  have l2 := min_le_right l₀ (δ / ((G + 1) * T))
  obtain ⟨e, i, Ψ, small, one, s⟩ := all _ l0 (min_le_left _ _)
  refine ⟨_, _, e, i, Ψ, l0, mul_nonneg l0.le G0, ?_, small, one, s⟩
  rw [le_div_iff₀ (by positivity)] at l2
  have := mul_pos l0 T0
  nlinarith

omit [Fintype κ] [DecidableEq κ] in
/-- **Every energy has a law.** Matter with the bounded energy `h` has a law that is continuous and does the same at every time. -/
theorem has_law {h : W →L[ℂ] W} (self : adjoint h = h) : ∃ R : ℝ → W ≃ₗᵢ[ℂ] W, (∀ w, Continuous fun t => R t w) ∧ (∀ s t w, R (s + t) w = R s (R t w)) ∧ ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t := by
  obtain ⟨M, ev, cont, group⟩ := Lawstands.fixed_law (U₀ := fun _ => LinearIsometryEquiv.refl ℂ W) (fun _ => continuous_const) self
  have group := group fun _ _ _ => rfl
  have zero : ∀ w, M 0 w = w := fun w => (M 0).injective (by rw [← group, add_zero])
  have back : ∀ s w, (M s).symm w = M (-s) w := fun s w => (M s).injective (by rw [LinearIsometryEquiv.apply_symm_apply, ← group, add_neg_cancel, zero])
  refine ⟨M, cont, group, fun w t => ?_⟩
  have d : HasDerivAt (fun s => M s w) (-Complex.I • h w) (-(t - t)) := by
    have := ev.moves w 0
    rw [zero] at this
    rw [sub_self, neg_zero]
    exact this
  have i : HasDerivAt (fun s => -(s - t)) (-1 : ℝ) t := ((hasDerivAt_id t).sub_const t).neg
  have a := ((M (-t)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (d.scomp t i)
  have e : (fun s => (M s).symm w) = fun s => M (-t) (M (-(s - t)) w) := funext fun s => by
    rw [back, ← group]
    congr 2
    ring
  rw [e]
  refine a.congr_deriv ?_
  show M (-t) ((-1 : ℝ) • -Complex.I • h w) = Complex.I • (M t).symm (h w)
  rw [neg_one_smul, neg_smul, neg_neg, map_smul, back]

end matter

/-- No state of the atom is left alone both by its energy and by its dipole. -/
theorem atom_apart {ω : ℝ} (ω0 : ω ≠ 0) : Apart ((ω : ℂ) • upper) (flip 1) := fun q one e1 e2 => by
  have k := Atomalways.atom_hit one ω 1 1
  rw [(Pushed.pushed_zero one).mpr e1, one_smul, (Pushed.pushed_zero one).mpr e2] at k
  have p := abs_pos.mpr ω0
  have m : 0 < min (|ω| / 2) (‖(1 : ℂ)‖ * |(1 : ℝ)|) := lt_min (by positivity) (by simp)
  rw [norm_zero, add_zero] at k
  exact absurd k (not_le.mpr m)

/-- **An atom with two levels in closed universes with the energy zero.** The numbers `y` and `T` belong to the atom and the waves. For every `δ` there is a universe in which the error in the time `T` is at most `δ`. In all of them the atom is changed by more than `y` on the average at some time up to `T`. -/
theorem atom_time {κ : Type u} [Fintype κ] [DecidableEq κ] [Nonempty κ] {f : κ → ℝ} (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) :
    ∃ R : ℝ → Two ≃ₗᵢ[ℂ] Two, (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((ω : ℂ) • upper) w)) t) ∧ ∃ y T : ℝ, 0 < y ∧ 0 < T ∧ ∀ δ, 0 < δ → ∃ (l g e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit Two), 0 < l ∧ 0 ≤ g ∧ g * T ≤ δ ∧ |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside (flip 1)) (fun k => l * ρ k) 0 Ψ g T y := by
  haveI : FiniteDimensional ℂ Two := Evenatom.two_fin
  haveI : Nontrivial Two := Evenchance.two_more
  obtain ⟨R, cont, group, hh⟩ := has_law (h := (ω : ℂ) • upper) (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal])
  exact ⟨R, hh, exact_time pos diff cont group hh (Inquanta.flip_sym 1) (atom_apart ω0) ρ some⟩

#print axioms exact_time
#print axioms has_law
#print axioms atom_apart
#print axioms atom_time
end Atomintime
