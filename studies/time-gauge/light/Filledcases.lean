import Filledstates

/- **Examples of closed universes with matter and infinitely many waves of light.** `Filledstates.there_are` has one condition: the quantities `g` and `d` commute with `e` and with all `A k`. Here are three cases in which it is fulfilled.
* `kept_masses`: the waves act on the matter in any way, and the masses are not changed by the light or by the energy of the matter. Then the light and the matter act on each other in the full way, but the masses only add a number in each state.
* `plain_waves`: the matter and its masses are of any kind, and each wave acts by a number.
* `two_bodies`: there are two bodies. The masses of the first body grow with the size of the universe, and the second body acts on all waves in any way. If no state of the first body is left alone both by its energy and by its masses, this body changes.

In each case `Wholeworld.world_time` says that the size tells a time of the matter and all light. But in these examples the light itself stays in states with one exact energy. In `two_bodies` the first body changes, and the second body and the light do not. In `kept_masses` no change is claimed at all. -/
namespace Filledcases
open ContinuousLinearMap Waveclocks Openfield Anyrest Wholeworld
open Sizelife (largest)
open Onedipole (Apart)
open Exactmarks (Differs)
open scoped InnerProductSpace

/-- **Such universes exist for every small mass.** `h` is the energy of the matter without the radiation `c`. `X` is a wanted energy of the light and the matter, and `B` is the largest error for it. `M` is the wanted largest size in units of the Compton wavelength, and `δ` is the largest error for it. `E`, `μ₀`, `G`, `y` and `J₀` do not depend on the mass `μ`. The last part says that the content changes, if `P` is true. -/
def Found {κ W : Type*} [Countable κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (f : κ → ℝ) (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (d : W →L[ℂ] W) (X B M δ : ℝ) (P : Prop) : Prop :=
  ∃ (E μ₀ G y : ℝ) (J₀ : ℕ), |E - X| ≤ B ∧ 0 < μ₀ ∧ 0 < G ∧ 0 < y ∧ ∀ μ, 0 < μ → μ ≤ μ₀ →
    ∃ (c : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (Φ : ℕ → Field κ W) (T : ℝ), Goes R ∧ (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w + (c : ℂ) • w)) t) ∧
      Universe f R A μ d Φ ∧ |μ * largest (c + E) - M| ≤ δ ∧ HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖Φ n‖ ^ 2) T ∧ (μ / √2) ^ 2 * T ≤ G ^ 2 ∧
      (P → ∀ J : ℕ, J₀ ≤ J → (J : ℝ) ≤ c + E - 1 / 2 → Differs (c + E - 1 / 2) J Φ y)

section cases_
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] [Nontrivial W]

/-- **The light acts on the matter in any way, and the masses are kept.** `d` commutes with the energy `h` of the matter and with all `A k`. It may be different from state to state. No change of the content is claimed here. -/
theorem kept_masses {f : κ → ℝ} (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) {A : κ → W →L[ℂ] W} (hA : Summable fun k => ‖A k‖ ^ 2) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (dh : d * h = h * d) (dA : ∀ k, d * A k = A k * d) (q₀ : κ →₀ ℕ) {M δ : ℝ} (M0 : 0 < M) (δ0 : 0 < δ) :
    Found f h A d (energy f q₀) (‖h‖ + 2 * (√(∑' k, ‖A k‖ ^ 2) * √((total q₀ : ℝ) + 1))) M δ False := by
  obtain ⟨E, μ₀, G, y, J₀, near, μ00, G0, y0, go⟩ := Filledstates.there_are pos few_ hA (map_zero adjoint) self sym (by rw [zero_mul, mul_zero]) dh (fun k => by rw [zero_mul, mul_zero]) dA q₀ M0 δ0
  refine ⟨E, μ₀, G, y, J₀, near, μ00, G0, y0, fun μ μ0 le => ?_⟩
  obtain ⟨c, R, Φ, T, law, gen, u, big, mean, bound, -⟩ := go μ μ0 le
  exact ⟨c, R, Φ, T, law, fun w t => by simpa only [zero_add] using gen w t, u, big, mean, bound, fun no => no.elim⟩

/-- **The matter and its masses are of any kind, and each wave acts by a number** `a k`. The content changes if no state of the matter is left alone both by `h` and by `d`. -/
theorem plain_waves {f : κ → ℝ} (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) {a : κ → ℂ} (hA : Summable fun k => ‖a k • (1 : W →L[ℂ] W)‖ ^ 2) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (q₀ : κ →₀ ℕ) {M δ : ℝ} (M0 : 0 < M) (δ0 : 0 < δ) :
    Found f h (fun k => a k • 1) d (energy f q₀) (‖(0 : W →L[ℂ] W)‖ + 2 * (√(∑' k, ‖a k • (1 : W →L[ℂ] W)‖ ^ 2) * √((total q₀ : ℝ) + 1))) M δ (Apart h d) := by
  obtain ⟨E, μ₀, G, y, J₀, near, μ00, G0, y0, go⟩ := Filledstates.there_are pos few_ hA self (map_zero adjoint) sym (by rw [zero_mul, mul_zero]) (by rw [zero_mul, mul_zero]) (fun k => by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]) (fun k => by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]) q₀ M0 δ0
  refine ⟨E, μ₀, G, y, J₀, near, μ00, G0, y0, fun μ μ0 le => ?_⟩
  obtain ⟨c, R, Φ, T, law, gen, rest⟩ := go μ μ0 le
  exact ⟨c, R, Φ, T, law, fun w t => by simpa only [add_zero] using gen w t, rest⟩

end cases_

section bodies
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q] {S : Type*} [Fintype S]

/-- The states of two bodies. The first one has the states `Q`, and the second one has the finitely many levels `S`. -/
abbrev Two (S Q : Type*) [Fintype S] [NormedAddCommGroup Q] := PiLp 2 fun _ : S => Q

/-- A quantity `B` of the first body. -/
noncomputable def first (B : Q →L[ℂ] Q) : Two S Q →L[ℂ] Two S Q := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i => B (x i)
    map_add' := fun x y => PiLp.ext fun i => by
      show B ((x + y) i) = B (x i) + B (y i)
      rw [PiLp.add_apply, map_add]
    map_smul' := fun c x => PiLp.ext fun i => by
      show B ((c • x) i) = c • B (x i)
      rw [PiLp.smul_apply, map_smul] }

/-- A quantity of the second body, given by a matrix. -/
noncomputable def second (m : Matrix S S ℂ) : Two S Q →L[ℂ] Two S Q := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i => ∑ j, m i j • x j
    map_add' := fun x y => PiLp.ext fun i => by
      show ∑ j, m i j • (x + y) j = ∑ j, m i j • x j + ∑ j, m i j • y j
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [PiLp.add_apply, smul_add]
    map_smul' := fun c x => PiLp.ext fun i => by
      show ∑ j, m i j • (c • x) j = c • ∑ j, m i j • x j
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [PiLp.smul_apply, smul_comm] }

theorem first_at (B : Q →L[ℂ] Q) (x : Two S Q) (i : S) : first B x i = B (x i) := rfl

theorem second_at (m : Matrix S S ℂ) (x : Two S Q) (i : S) : second m x i = ∑ j, m i j • x j := rfl

/-- The two bodies do not act on each other directly. -/
theorem first_second (B : Q →L[ℂ] Q) (m : Matrix S S ℂ) : first B * second m = second m * first (S := S) B := ContinuousLinearMap.ext fun x => PiLp.ext fun i => by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, first_at, second_at, second_at, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, first_at]

/-- If no state of the first body is left alone by both, the same is true for the two bodies together. -/
theorem first_apart {h d : Q →L[ℂ] Q} (apart : Apart h d) : Apart (first (S := S) h) (first d) := fun x one ⟨a, ha⟩ ⟨b, hb⟩ => by
  have some : ∃ i, x i ≠ 0 := by
    by_contra none
    push_neg at none
    have z : x = 0 := PiLp.ext none
    rw [z, norm_zero] at one
    exact zero_ne_one one
  obtain ⟨i, hi⟩ := some
  have ga : h (x i) = a • x i := congrArg (fun y : Two S Q => y i) ha
  have db : d (x i) = b • x i := congrArg (fun y : Two S Q => y i) hb
  refine apart (((‖x i‖⁻¹ : ℝ) : ℂ) • x i) ?_ ⟨a, by rw [map_smul, ga, smul_comm]⟩ ⟨b, by rw [map_smul, db, smul_comm]⟩
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]

variable [CompleteSpace Q]

theorem first_self {B : Q →L[ℂ] Q} (self : ∀ v w, ⟪B v, w⟫_ℂ = ⟪v, B w⟫_ℂ) : adjoint (first (S := S) B) = first B := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => self _ _

theorem second_self {m : Matrix S S ℂ} (self : ∀ i j, (starRingEnd ℂ) (m j i) = m i j) : adjoint (second (Q := Q) m) = second m := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [second_at, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [self i j]

/-- **A closed universe with two bodies and infinitely many waves.** The first body has finitely many independent states and the energy `h`. Its masses act by `μ a d`, in proportion to the size `a` of the universe. The second body has the levels `S` and the energy `m`. It acts on each wave `k` by any matrix `b k`, with the true strength, so all waves act on each other through it. The sum of the squares of the strengths is finite. Then for every wanted largest size and every small enough mass there is such a universe with the whole energy zero. If no state of the first body is left alone both by `h` and by `d`, this body changes from mark to mark of the size. The second body and the light together keep one exact energy. -/
theorem two_bodies [Nontrivial Q] [Nonempty S] {κ : Type*} [Countable κ] {f : κ → ℝ} (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) {b : κ → Matrix S S ℂ} (hb : Summable fun k => ‖second (Q := Q) (b k)‖ ^ 2)
    {h d : Q →L[ℂ] Q} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) {m : Matrix S S ℂ} (sm : ∀ i j, (starRingEnd ℂ) (m j i) = m i j) (q₀ : κ →₀ ℕ) {M δ : ℝ} (M0 : 0 < M) (δ0 : 0 < δ) :
    Found f (first h + second m) (fun k => second (b k)) (first d) (energy f q₀) (‖second (Q := Q) m‖ + 2 * (√(∑' k, ‖second (Q := Q) (b k)‖ ^ 2) * √((total q₀ : ℝ) + 1))) M δ (Apart h d) := by
  haveI : Nontrivial (Two S Q) := by
    obtain ⟨w, hw⟩ := exists_ne (0 : Q)
    obtain ⟨i⟩ := ‹Nonempty S›
    exact ⟨⟨WithLp.toLp 2 fun _ => w, 0, fun z => hw (congrArg (fun y : Two S Q => y i) z)⟩⟩
  obtain ⟨E, μ₀, G, y, J₀, near, μ00, G0, y0, go⟩ := Filledstates.there_are pos few_ hb (first_self self) (second_self sm) (first_self sym) (first_second h m) (first_second d m) (fun k => first_second h (b k)) (fun k => first_second d (b k)) q₀ M0 δ0
  refine ⟨E, μ₀, G, y, J₀, near, μ00, G0, y0, fun μ μ0 le => ?_⟩
  obtain ⟨c, R, Φ, T, law, gen, u, big, mean, bound, change⟩ := go μ μ0 le
  exact ⟨c, R, Φ, T, law, gen, u, big, mean, bound, fun apart => change (first_apart apart)⟩

end bodies

#print axioms kept_masses
#print axioms plain_waves
#print axioms first_at
#print axioms second_at
#print axioms first_second
#print axioms first_apart
#print axioms first_self
#print axioms second_self
#print axioms two_bodies
end Filledcases
