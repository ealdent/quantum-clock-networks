import Exactmarks
import Zeroenergy

/- **Time from exclusive answers in a closed universe whose whole energy is zero.** The universe has a size, one wave of true light, and matter. The size has the levels `m = 0, 1, 2, ...`, and the level `m` has the negative energy `-2 m`, as in `Populated`. `Zero` is the equation "whole energy times state = 0", written out for every level of the size and every number of quanta. **In every solution, for every level of the size that can be found, the marks of the wave tell the time of the matter** (`every_size`). And there are solutions whose size has one sharp level, in which the marks are as exact and as fine as one likes and the matter changes (`universe_clock`, `atom_universe`). The equation is the one of `Zeroenergy` and `Timeandchange` (`same_equation`). -/
namespace Zerosum
open ContinuousLinearMap Nearnumber Wavedial Exactmarks
open OneTime (turn turn_add turn_norm)
open Waveclocks (energy)
open Lightclock (Timeless)
open Asklight (acts)
open Populated (sizes does)
open Anymatter (floor)
open Strongstate (later)
open Onedipole (Apart)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The whole energy is zero.** `Ψ m n` is the state of the matter that belongs to the level `m` of the size and to `n` quanta of the wave. The energies are `f n` for the wave, `-2 m` for the size, `h + e` for the matter, and the energy between the wave and the matter with the true strength of light. All of them together give zero. No number of quanta and no size is cut off. -/
structure Zero (f : ℝ) (h A : W →L[ℂ] W) (e : ℝ) (Ψ : ℕ → ℕ → W) : Prop where
  one : HasSum (fun p : ℕ × ℕ => ‖Ψ p.1 p.2‖ ^ 2) 1
  rule : ∀ m n : ℕ, ((f * n : ℝ) : ℂ) • Ψ m n + ((-(2 * m) : ℝ) : ℂ) • Ψ m n + (h (Ψ m n) + (e : ℂ) • Ψ m n)
    + ((√(n : ℝ) : ℂ) • A (Ψ m (n - 1)) + (√((n : ℝ) + 1) : ℂ) • adjoint A (Ψ m (n + 1))) = 0

/-- The chance to find the level `m` of the size. -/
noncomputable def chance (Ψ : ℕ → ℕ → W) (m : ℕ) : ℝ := ∑' n, ‖Ψ m n‖ ^ 2

/-- The state of light and matter that belongs to the level `m`, scaled to the length one. -/
noncomputable def at_level (Ψ : ℕ → ℕ → W) (m n : ℕ) : W := (((√(chance Ψ m))⁻¹ : ℝ) : ℂ) • Ψ m n

/-- **At each size, light and matter have one exact energy.** It is positive and equal to the negative energy of the size, up to the constant `e`. -/
theorem Zero.level {f e : ℝ} {h A : W →L[ℂ] W} {Ψ : ℕ → ℕ → W} (z : Zero f h A e Ψ) {m : ℕ} (found : 0 < chance Ψ m) : Still f h A (2 * m - e) (at_level Ψ m) where
  one := by
    have s : HasSum (fun n => ‖Ψ m n‖ ^ 2) (chance Ψ m) := (z.one.summable.prod_factor m).hasSum
    have k := s.mul_left (chance Ψ m)⁻¹
    rw [inv_mul_cancel₀ found.ne'] at k
    refine k.congr_fun ?_
    intro n
    rw [at_level, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt found.le]
  rule n := by
    have k := z.rule m n
    have g : ((2 * m - e - f * n : ℝ) : ℂ) • Ψ m n - h (Ψ m n) = (√(n : ℝ) : ℂ) • A (Ψ m (n - 1)) + (√((n : ℝ) + 1) : ℂ) • adjoint A (Ψ m (n + 1)) := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← k]
      push_cast
      module
    simp only [at_level, map_smul]
    rw [smul_comm _ (((√(chance Ψ m))⁻¹ : ℝ) : ℂ) (Ψ m n), ← smul_sub, g, smul_add, smul_comm (√(n : ℝ) : ℂ), smul_comm (√((n : ℝ) + 1) : ℂ)]

/-- **In every universe without energy the marks tell the time, at every size.** The state of the universe may be spread over many sizes. Ask for the size. If the answer is `m`, then the wave has about `(2 m - e) / f` quanta, and its marks tell the time of the matter. The constant `Q` is the same for all solutions and all sizes. -/
theorem every_size {f D G : ℝ} (f0 : 0 < f) (D0 : 0 ≤ D) (G0 : 0 ≤ G) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (h d : W →L[ℂ] W) (l e : ℝ) (Ψ : ℕ → ℕ → W), adjoint h = h → adjoint d = d → ‖h‖ ≤ D → Zero f h ((l : ℂ) • d) e Ψ →
    ∀ m J : ℕ, 0 < chance Ψ m → ‖(l : ℂ) • d‖ * √((2 * m - e) / f + 1) ≤ G → 2 ≤ J → (J : ℝ) ≤ (2 * m - e) / f →
      Tells f h d l (2 * m - e) (at_level Ψ m) J (Q * (1 / ((2 * m - e) / f) + 1 / (J : ℝ) ^ 2)) := by
  obtain ⟨Q, Q0, tell⟩ := every_solution (W := W) f0 D0 G0
  exact ⟨Q, Q0, fun h d l e Ψ self sym hD z m J found hG J2 le => tell h d l _ _ J self sym hD hG (z.level found) J2 le⟩

/-- **Light and matter in a universe with one sharp size** `i`. -/
def sized (i : ℕ) (φ : ℕ → W) (m n : ℕ) : W := if m = i then φ n else 0

/-- **The size pays for light and matter.** If light and matter have the energy `E`, and `e = 2 i - E`, then the universe with the size `i` has no energy as a whole. -/
theorem pays {f E e : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (s : Still f h A E φ) {i : ℕ} (fits : e = 2 * i - E) : Zero f h A e (sized i φ) where
  one := by
    have inj : Function.Injective fun n : ℕ => (i, n) := fun a b k => (Prod.ext_iff.mp k).2
    refine (inj.hasSum_iff fun p hp => ?_).mp ?_
    · have : p.1 ≠ i := fun k => hp ⟨p.2, Prod.ext k.symm rfl⟩
      simp [sized, this]
    · simpa [Function.comp_def, sized] using s.one
  rule m n := by
    by_cases k : m = i
    · subst k
      simp only [sized, if_true]
      rw [← s.rule n, fits]
      push_cast
      module
    · simp [sized, k]

theorem sized_chance {f E : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (s : Still f h A E φ) (i : ℕ) : chance (sized i φ) i = 1 ∧ at_level (sized i φ) i = φ := by
  have a : chance (sized i φ) i = 1 := by simpa [chance, sized] using s.one.tsum_eq
  exact ⟨a, funext fun n => by rw [at_level, a]; simp [sized]⟩

/-- **The equation is the one of the earlier files.** There the matter has a law `R`, and the state of size and matter is an element of the space with all sizes. `sizes` is the law of size and matter, with the energy `-2 m` for the level `m`. -/
theorem same_equation {f E e : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (s : Still f h A E φ) {R : ℝ → W ≃ₗᵢ[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) {i : ℕ} (fits : e = 2 * i - E) :
    Timeless (fun _ : Unit => f) (sizes (later e R)) (does fun _ => A) 0 fun n => floor i (φ (n ())) := by
  refine Zeroenergy.none_left (E := E) (fun n t => ?_) fits
  have en : energy (fun _ : Unit => f) n = f * n () := by
    obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single () k := ⟨n (), by ext; simp⟩
    rw [Waveclocks.energy_one, mul_comm]
    simp
  have a : acts (fun _ : Unit => A) (fun n => φ (n ())) n = ((E - f * n () : ℝ) : ℂ) • φ (n ()) - h (φ (n ())) := by
    rw [s.rule, acts, Fintype.sum_unique]
    simp
  have tm : HasDerivAt (fun t : ℝ => turn ((f * n () - E) * t)) (((f * n () - E : ℝ) * Complex.I : ℂ) * turn ((f * n () - E) * t)) t := by
    have k := ((((hasDerivAt_id t).const_mul (f * n () - E)).ofReal_comp).mul_const Complex.I).cexp
    refine k.congr_deriv ?_
    simp only [turn, id, mul_one]
    ring
  rw [en, a]
  refine (tm.smul (hh (φ (n ())) t)).congr_deriv ?_
  rw [(R t).symm.map_sub, (R t).symm.map_smul]
  push_cast
  module

/-- What is left at a mark, in the universe: the matter of this mark, at the same size. -/
theorem left_floor (i : ℕ) (N : ℝ) (J : ℕ) (φ : ℕ → W) (b : ℕ) : left N J (fun n => floor i (φ n)) b = floor i (left N J φ b) := by
  rw [left, left, map_sum]
  exact Finset.sum_congr rfl fun n _ => (map_smul _ _ _).symm

omit [CompleteSpace W] in
/-- A larger error is allowed. -/
theorem weaker {f : ℝ} {h d : W →L[ℂ] W} {l E : ℝ} {φ : ℕ → W} {J : ℕ} {δ δ' : ℝ} (t : Tells f h d l E φ J δ) (le : δ ≤ δ') : Tells f h d l E φ J δ' := by
  refine ⟨t.fits, by linarith [t.others], fun b hb => (t.even b hb).trans le, ?_⟩
  obtain ⟨ψ, sol, k⟩ := t.one
  exact ⟨ψ, sol, fun b => (k b).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

/-- **A closed universe without energy, in which a clock with exclusive answers runs.** The matter has finitely many levels, and no state is left alone both by its energy `h` and by its coupling `d`. The change `y` is fixed. For every error `δ` and every small enough strength `l` of single quanta there is a state `Ψ` of size, light and matter.
* The whole energy times `Ψ` is zero. So nothing in `Ψ` changes.
* The size has one sharp level `i`, its energy `-2 i` is at most `-1 / δ`, and it is equal to minus the energy `E + e` of light and matter. Here `e` is a constant energy of the matter of size at most one.
* The `2 J` marks of the wave are closer than the share `δ` of a round. They tell the time of the matter with an error of at most `δ`.
* The matter changes from mark to mark by more than `y`. -/
theorem universe_clock [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e E : ℝ) (i J : ℕ) (Ψ : ℕ → ℕ → W), |e| ≤ 1 ∧ -(2 * i : ℝ) + (E + e) = 0 ∧ -(2 * i : ℝ) ≤ -(1 / δ) ∧
      Zero f h ((l : ℂ) • d) e Ψ ∧ (∀ m ≠ i, ∀ n, Ψ m n = 0) ∧ 0 < J ∧ 1 / (2 * J : ℝ) ≤ δ ∧ Tells f h d l E (Ψ i) J δ ∧ Differs (E / f) J (Ψ i) y := by
  obtain ⟨y, y0, all⟩ := exact_clock f0 self sym apart
  refine ⟨y, y0, fun δ δ0 => ?_⟩
  have c0 : 0 < f / (2 * (1 / δ + 1)) := by positivity
  obtain ⟨l₀, l00, some⟩ := all (min δ (f / (2 * (1 / δ + 1)))) (lt_min δ0 c0)
  refine ⟨l₀, l00, fun l l0 le => ?_⟩
  obtain ⟨E, φ, J, J0, fine, s, t, c⟩ := some l l0 le
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  have JN : (J : ℝ) ≤ E / f := (Nat.le_floor_iff' J0.ne').mp t.fits
  have big : 1 / δ + 1 ≤ E := by
    have a := fine.trans (min_le_right _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at a
    rw [le_div_iff₀ f0] at JN
    linarith
  have E0 : 0 ≤ E := le_trans (by positivity) big
  obtain ⟨i, e, fits, small⟩ := Zeroenergy.size_fits E0
  have small' := abs_le.mp small
  have same : sized i φ i = φ := funext fun n => by simp [sized]
  refine ⟨e, E, i, J, sized i φ, small, by linarith, by linarith, pays s fits, fun m hm n => by simp [sized, hm], J0, fine.trans (min_le_left _ _), ?_, ?_⟩
  · rw [same]
    exact weaker t (min_le_left _ _)
  · rw [same]
    exact c

/-- **The same for an atom with two levels** with the distance `ω`, which couples to the wave by its dipole. -/
theorem atom_universe {f ω : ℝ} (f0 : 0 < f) (ω0 : ω ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e E : ℝ) (i J : ℕ) (Ψ : ℕ → ℕ → Lawstands.Two), |e| ≤ 1 ∧ -(2 * i : ℝ) + (E + e) = 0 ∧ -(2 * i : ℝ) ≤ -(1 / δ) ∧
      Zero f ((ω : ℂ) • Movedatom.upper) ((l : ℂ) • Inquanta.flip 1) e Ψ ∧ (∀ m ≠ i, ∀ n, Ψ m n = 0) ∧ 0 < J ∧ 1 / (2 * J : ℝ) ≤ δ ∧ Tells f ((ω : ℂ) • Movedatom.upper) (Inquanta.flip 1) l E (Ψ i) J δ ∧ Differs (E / f) J (Ψ i) y := by
  haveI : FiniteDimensional ℂ Lawstands.Two := Evenatom.two_fin
  haveI : Nontrivial Lawstands.Two := Evenchance.two_more
  exact universe_clock f0 (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal]) (Inquanta.flip_sym 1) (Atomintime.atom_apart ω0)

#print axioms Zero.level
#print axioms every_size
#print axioms pays
#print axioms sized_chance
#print axioms same_equation
#print axioms left_floor
#print axioms weaker
#print axioms universe_clock
#print axioms atom_universe
end Zerosum
