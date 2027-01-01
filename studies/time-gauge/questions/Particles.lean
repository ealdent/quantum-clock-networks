import Contents
import Fermions

/- A universe with everything that has been observed, and with the fermions, such as electrons, quarks and neutrinos. All is written out, as in `Contents`. -/
namespace Particles
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Observed Laden Contents Fermions
open scoped Topology ComplexConjugate

variable {X K S : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] (a : K → X) (b : K → Option (Fin 3))

/-- What the fermions do besides having a mass: the matrix `z x` holds what happens at the place `x`. It may depend on one over the size of the place, on all else that one sees from there, and on what one measures of the heavy fields. -/
noncomputable def does (z : X → S → S → ℝ → (X × Fin 5 → ℝ) → (K → ℝ) → ℂ) (s r : S) (y : (X × Fin 5) ⊕ K → ℝ) : ℂ :=
  ∑ x, z x s r (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y)) fun k => Real.exp (gain (look a b) k (low y)) * y (Sum.inr k)

variable {z : X → S → S → ℝ → (X × Fin 5 → ℝ) → (K → ℝ) → ℂ} {c : X → ℝ → (X × Fin 5 → ℝ) → ℝ}

omit [DecidableEq K] [Fintype K] [Fintype S] [DecidableEq S] in
theorem does_cont (cz : ∀ x s r, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => z x s r q.1 q.2.1 q.2.2) (s r : S) : Continuous (does a b z s r) :=
  continuous_finset_sum _ fun x _ => (cz x s r).comp (((Real.continuous_exp.comp (continuous_apply _).neg)).prodMk
    (((view_cont x).comp (continuous_pi fun _ => continuous_apply _)).prodMk (continuous_pi fun k => (Real.continuous_exp.comp (gain_low _ k)).mul (continuous_apply _))))

omit [Fintype S] [DecidableEq S] in
/-- **Going from place to place dies out** as one over the size, **and acting on a heavy field dies out** as the field. The square root of the volume that belongs to every fermion is counted in the wave function, so the energy of two fermions goes with the volume to the power zero. -/
theorem weak (cc : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) => c x q.1 q.2) (thin : ∀ x s r ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → ‖z x s r ε o φ‖ ≤ c x ε o * (ε + ∑ k, |φ k|)) (s r : S) :
    Weak (part a b) (sizes X) fun y => ‖does a b z s r y‖ := by
  have g : ∀ x : X, Grows (fun y : X × Fin 5 → ℝ => Real.exp (-y (x, 0))) (up (sizes X)) (-1) := fun x => Scales.grows (fun y t => by
    simp only [up_size]; rw [neg_add, Real.exp_add, neg_one_mul, mul_comm]) (by fun_prop)
  have g' : ∀ k : K, Grows (fun y : X × Fin 5 → ℝ => Real.exp (gain (look a b) k y)) (up (sizes X)) (mark (b k) 0) := fun k => Scales.grows (fun y t => by
    simp only [gain_add, gain_smul, look_up]
    rw [Real.exp_add, mul_comm, mul_comm t]) (Real.continuous_exp.comp (gain_smooth (m := 0) _ k).continuous)
  have w : ∀ x, Weak (part a b) (sizes X) fun y : (X × Fin 5) ⊕ K → ℝ => |c x (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y))| * Real.exp (-y (Sum.inl (x, 0))) := fun x =>
    Weak.of ((settles (cc x) x).mul (g x)) (fun _ => 0) (by simp) fun y => by
      simp only [pow_zero, Finset.prod_const_one, mul_one]
      rw [abs_of_nonneg (by positivity)]; exact le_rfl
  have w' : ∀ x k, Weak (part a b) (sizes X) fun y : (X × Fin 5) ⊕ K → ℝ => |c x (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y))| * (Real.exp (gain (look a b) k (low y)) * |y (Sum.inr k)|) := fun x k =>
    Weak.of ((settles (cc x) x).mul (g' k)) (fun l => if l = k then 1 else 0) (by rw [count, part_up]; push_cast; linarith) fun y => by
      rw [alone, abs_of_nonneg (by positivity), pow_one, ← mul_assoc]; exact le_rfl
  refine (Weak.sum Finset.univ fun x => (w x).add (Weak.sum Finset.univ fun k => w' x k)).less (f := look a b) (fun k => by rw [look_up, part_up]; linarith) fun y hy => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have q := thin x s r (Real.exp (-y (Sum.inl (x, 0)))) (view x (low y)) (fun k => Real.exp (gain (look a b) k (low y)) * y (Sum.inr k)) (Real.exp_pos _) fun k => by
    rw [abs_mul, Real.abs_exp]; exact hy k
  refine (q.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => abs_nonneg _)))).trans (le_of_eq ?_)
  rw [mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [abs_mul, Real.abs_exp])

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {j : Many S ((X × Fin 5) ⊕ K) →ₗᵢ[ℂ] J} {U : X → ℝ → (X × Fin 5 → ℝ) → (K → ℝ) → ℝ} {c' : X → ℝ → (X × Fin 5 → ℝ) → ℝ}

/-- The constraint without the fermions, as in `Contents.emerges`. -/
noncomputable def rest (Λ : ℝ) (V : X → (Fin 2 → ℝ) → ℝ) (w : X → X → ℝ) (M R : X → ℝ → ℝ) (m : K → ℝ) (U : X → ℝ → (X × Fin 5 → ℝ) → (K → ℝ) → ℝ) : (((X × Fin 5) ⊕ K → ℝ) → ℂ) → ((X × Fin 5) ⊕ K → ℝ) → ℂ :=
  flux (all (part a b) factor) (full (sizes X) (part a b) Λ (bent V w) (dust M) (light R) m (acts a b U))

/-- The matrix of the fermions. `E s` is the sum of their masses in the way `s`. -/
noncomputable def matrix (E : S → ℝ) (z : X → S → S → ℝ → (X × Fin 5 → ℝ) → (K → ℝ) → ℂ) (s r : S) (y : (X × Fin 5) ⊕ K → ℝ) : ℂ := (if s = r then (E s : ℂ) else 0) + does a b z s r y

/-- **Time in a universe with everything that is observed, heavy fields that act on each other, and fermions**, in the time of clocks that are carried along.
    To what stands in `Contents.emerges` there come any finite number of ways `s` in which fermions occupy the places. They have any masses. They go from place to place, are turned by the curvature and by the other fields, and act on the heavy fields and on each other, with any symmetric matrix that dies out as one over the size or as a heavy field. -/
theorem emerges [Nonempty X] [Nonempty S] {Λ : ℝ} (lam : 0 < Λ) {V : X → (Fin 2 → ℝ) → ℝ} (sV : ∀ x, ContDiff ℝ 2 (V x)) (w : X → X → ℝ) {M : X → ℝ → ℝ} (sM : ∀ x, ContDiff ℝ 2 (M x)) {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x))
    {m : K → ℝ} (heavy : ∀ k, (if b k = none then 3 / 4 else 1 / 12) * Λ < m k ^ 2) (cU : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => U x q.1 q.2.1 q.2.2) (cc' : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) => c' x q.1 q.2)
    (thin' : ∀ x ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → |U x ε o φ| ≤ c' x ε o * ∑ k, (|φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|))
    (E : S → ℝ) (cz : ∀ x s r, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => z x s r q.1 q.2.1 q.2.2) (herm : ∀ x s r ε o φ, conj (z x s r ε o φ) = z x r s ε o φ) (cc : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) => c x q.1 q.2)
    (thin : ∀ x s r ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → ‖z x s r ε o φ‖ ≤ c x ε o * (ε + ∑ k, |φ k|)) :
    Fermions.Emerges j (rest a b Λ V w M R m U) (matrix a b E z) := by
  refine Fermions.emerges (Observed.whole lam sV w sM cR) (by norm_num : (-1 : ℝ) < 0) (light_thins cR) _ (fun k => ?_) (acts_cont a b cU) (Contents.weak a b cc' thin') E (does_cont a b cz) (fun s r y => ?_) (weak a b cc thin)
  · refine lt_of_eq_of_lt ?_ (heavy k)
    rw [part_up]
    rcases b k with _ | i
    · rw [mark_none, if_pos rfl]; ring
    · rw [mark_some, if_neg (by simp)]; ring
  · unfold does
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => herm x s r _ _ _

omit [CompleteSpace J] [Fintype K] [DecidableEq K] [Fintype S] in
/-- The matrix is symmetric when `z` is. -/
theorem matrix_herm (E : S → ℝ) (herm : ∀ x s r ε o φ, conj (z x s r ε o φ) = z x r s ε o φ) (s r : S) (y : (X × Fin 5) ⊕ K → ℝ) : conj (matrix a b E z s r y) = matrix a b E z r s y := by
  unfold matrix does
  rw [map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun x _ => herm x s r _ _ _)
  by_cases h : s = r
  · subst h; rw [if_pos rfl, Complex.conj_ofReal]
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

/-- **There is an energy operator** for this universe, when the laws have a mirror image. It takes every number to its complex conjugate, as a reversal of all motions does, and it mixes the ways by a matrix `u` that keeps lengths and mixes only ways of the same mass. Reversing the motion of an electron twice gives a minus sign, and this is covered: nothing is asked of what comes out when it is done twice. -/
theorem energy (dense : DenseRange j) {Λ : ℝ} {V : X → (Fin 2 → ℝ) → ℝ} (cV : ∀ x, ContDiff ℝ 2 (V x)) (w : X → X → ℝ) {M : X → ℝ → ℝ} (cM : ∀ x, ContDiff ℝ 2 (M x)) {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x)) [Nonempty X] (lam : 0 < Λ)
    (m : K → ℝ) (cU : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => U x q.1 q.2.1 q.2.2) (E : S → ℝ) (cz : ∀ x s r, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => z x s r q.1 q.2.1 q.2.2) (herm : ∀ x s r ε o φ, conj (z x s r ε o φ) = z x r s ε o φ)
    {u : S → S → ℂ} (one : ∀ r q, ∑ s, conj (u s r) * u s q = if r = q then 1 else 0) (one' : ∀ s q, ∑ r, u s r * conj (u q r) = if s = q then 1 else 0) (masses : ∀ s r, u s r ≠ 0 → E s = E r) (image : ∀ x s q ε o φ, ∑ r, z x s r ε o φ * u r q = ∑ r, u s r * conj (z x r q ε o φ)) :
    ∃ W, Fermions.Energy j (rest a b Λ V w M R m U) (matrix a b E z) W := by
  have c := Observed.whole lam cV w cM cR
  refine exists_energy dense (Massive.all_even _ c.even) (Massive.all_smooth _ c.factor) (full_cont c.curve.continuous c.rest.continuous c.cont (acts_cont a b cU)) (fun s r => continuous_const.add (does_cont a b cz s r)) (matrix_herm a b E herm) one one' fun s q y => ?_
  have e1 : ∀ r, matrix a b E z s r y * u r q = (if s = r then (E s : ℂ) * u r q else 0) + does a b z s r y * u r q := fun r => by
    unfold matrix; rw [add_mul]; split_ifs <;> simp
  have e2 : ∀ r, u s r * conj (matrix a b E z r q y) = (if q = r then u s r * (E r : ℂ) else 0) + u s r * conj (does a b z r q y) := fun r => by
    unfold matrix; rw [map_add, mul_add]
    by_cases h : q = r
    · rw [if_pos h, if_pos h.symm, Complex.conj_ofReal]
    · rw [if_neg h, if_neg (Ne.symm h), map_zero, mul_zero]
  rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_congr rfl fun r _ => e2 r, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : u s q = 0
    · rw [h, mul_zero, zero_mul]
    · rw [masses s q h, mul_comm]
  · unfold does
    simp only [Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun r x => u s r * conj _)]
    exact Finset.sum_congr rfl fun x _ => image x s q _ _ _

/-- **There is an energy operator** for this universe **whatever the matrix of the fermions is**, also when the laws are not the same for matter and antimatter and have no mirror image at all, if there is room for a second copy beside it. -/
theorem wider {j : Many (S ⊕ S) ((X × Fin 5) ⊕ K) →ₗᵢ[ℂ] J} (dense : DenseRange j) {Λ : ℝ} {V : X → (Fin 2 → ℝ) → ℝ} (cV : ∀ x, ContDiff ℝ 2 (V x)) (w : X → X → ℝ) {M : X → ℝ → ℝ} (cM : ∀ x, ContDiff ℝ 2 (M x)) {R : X → ℝ → ℝ} (cR : ∀ x, Continuous (R x)) [Nonempty X] (lam : 0 < Λ)
    (m : K → ℝ) (cU : ∀ x, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => U x q.1 q.2.1 q.2.2) (E : S → ℝ) (cz : ∀ x s r, Continuous fun q : ℝ × (X × Fin 5 → ℝ) × (K → ℝ) => z x s r q.1 q.2.1 q.2.2) (herm : ∀ x s r ε o φ, conj (z x s r ε o φ) = z x r s ε o φ) :
    ∃ W, Fermions.Energy (j.comp first) (rest a b Λ V w M R m U) (matrix a b E z) W := by
  have c := Observed.whole lam cV w cM cR
  exact exists_wider dense (Massive.all_even _ c.even) (Massive.all_smooth _ c.factor) (full_cont c.curve.continuous c.rest.continuous c.cont (acts_cont a b cU)) (fun s r => continuous_const.add (does_cont a b cz s r)) (matrix_herm a b E herm)

#print axioms weak
#print axioms emerges
#print axioms energy
#print axioms wider
end Particles
