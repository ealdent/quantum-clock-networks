import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/- Every order at once. The state is the exponential of S, and S is a series in powers of the size a, whose
   coefficients are functions of the shape of space and may contain powers of log a. If space has an odd number of
   dimensions, the constraint allows log a in one place only, and there it is the time of the matter. -/
namespace Orders

/-- **Functions of the shape of space and of log a.** The numbers are in a field 𝕜, and it can be the complex numbers or the
    series in powers of ħ. δ is the derivative by log a. Δ is the kinetic term of the
    shape, of second order, and Γ is the form that belongs to it. Each coefficient has finitely many powers of log a. -/
structure Shapes (𝕜 R : Type*) [Field 𝕜] [CommRing R] [Algebra 𝕜 R] where
  δ : R →ₗ[𝕜] R
  Δ : R →ₗ[𝕜] R
  Γ : R →ₗ[𝕜] R →ₗ[𝕜] R
  mul : ∀ x y, δ (x * y) = δ x * y + x * δ y
  swap : ∀ x, δ (Δ x) = Δ (δ x)
  form : ∀ x y, δ (Γ x y) = Γ (δ x) y + Γ x (δ y)
  ends : ∀ x, ∃ k : ℕ, (δ ^ k) x = 0

variable {𝕜 R : Type*} [Field 𝕜] [CommRing R] [Algebra 𝕜 R] (W : Shapes 𝕜 R)

/-- The derivative of a series by log a: the coefficient of the power m. -/
def Shapes.D (T : ℤ → R) (m : ℤ) : R := (m : 𝕜) • T m + W.δ (T m)

/-- The right side of the constraint at the power e, for n dimensions of space. The numbers A, A', A'' contain ħ, the strength of
    gravity and the order of the factors. F has the energy of curved space and of other contents. -/
def Shapes.right (n : ℤ) (A A' A'' : 𝕜) (F T : ℤ → R) (e : ℤ) : R :=
  A • W.D (W.D T) e + A' • W.D T e + A'' • W.Δ (T e) + ∑ i ∈ Finset.Icc (e - n + 1) (n - 1), (W.Γ (T i) (T (e - i)) - W.D T i * W.D T (e - i)) + F e

/-- **The constraint, power by power.** T is what is left of S when the background and the one logarithm are taken out. It
    grows less than the background. -/
structure Shapes.Solves (n : ℤ) (β A A' A'' : 𝕜) (F T : ℤ → R) : Prop where
  less : ∀ m, n ≤ m → T m = 0
  each : ∀ e, β • W.D T (e - n) = W.right n A A' A'' F T e

/-- What the contents may be: no logarithms, less than the background, and between the powers n and 2n only even powers.
    Curved space has the power 2n - 2. -/
structure Shapes.Fair (n : ℤ) (F : ℤ → R) : Prop where
  calm : ∀ e, W.δ (F e) = 0
  less : ∀ e, 2 * n ≤ e → F e = 0
  even : ∀ e, n ≤ e → Odd e → F e = 0

variable {W}

/-- If z t + δt has no logarithm, then t has none, unless z is zero. -/
theorem still {z : 𝕜} (hz : z ≠ 0) {t : R} (h : W.δ (z • t + W.δ t) = 0) : W.δ t = 0 := by
  obtain ⟨k, hk⟩ := W.ends (W.δ t)
  have e : W.δ (W.δ t) = (-z) • W.δ t := by
    rw [map_add, map_smul] at h; rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
  have p : ∀ j : ℕ, (W.δ ^ j) (W.δ t) = (-z) ^ j • W.δ t := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, e, smul_smul, pow_succ]
  rw [p] at hk
  exact (smul_eq_zero_iff_right (pow_ne_zero k (neg_ne_zero.mpr hz))).mp hk

theorem zero {z : 𝕜} (hz : z ≠ 0) {t : R} (h : z • t + W.δ t = 0) : t = 0 := by
  have s := still hz (by rw [h, map_zero])
  rw [s, add_zero] at h
  exact (smul_eq_zero_iff_right hz).mp h

theorem D_calm {T : ℤ → R} {m : ℤ} (h : W.δ (T m) = 0) : W.δ (W.D T m) = 0 := by unfold Shapes.D; rw [map_add, map_smul, h]; simp
theorem D_zero {T : ℤ → R} {m : ℤ} (h : T m = 0) : W.D T m = 0 := by unfold Shapes.D; rw [h]; simp

variable [CharZero 𝕜] {n : ℤ} {β A A' A'' : 𝕜} {F T : ℤ → R}

omit [CharZero 𝕜] in
/-- What is without logarithms above the power m has none on the right side at the power m + n. -/
theorem right_calm (f : W.Fair n F) (hn : 0 < n) {m : ℤ} (above : ∀ i, m < i → W.δ (T i) = 0) : W.δ (W.right n A A' A'' F T (m + n)) = 0 := by
  have a := above (m + n) (by omega)
  have s : W.δ (∑ i ∈ Finset.Icc (m + n - n + 1) (n - 1), (W.Γ (T i) (T (m + n - i)) - W.D T i * W.D T (m + n - i))) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    have u := above i (by omega)
    have v := above (m + n - i) (by omega)
    rw [map_sub, W.form, W.mul, u, v, D_calm u, D_calm v]; simp
  unfold Shapes.right
  rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, W.swap, a, D_calm (D_calm a), D_calm a, s, f.calm]; simp

omit [CharZero 𝕜] in
/-- The right side at an odd power is zero, if all even positive powers above are missing. -/
theorem right_odd (f : W.Fair n F) {m : ℤ} (m0 : 0 ≤ m) (o : Odd (m + n)) (less : ∀ i, n ≤ i → T i = 0) (above : ∀ i, m < i → Even i → T i = 0) :
    W.right n A A' A'' F T (m + n) = 0 := by
  have a := less (m + n) (by omega)
  have s : ∑ i ∈ Finset.Icc (m + n - n + 1) (n - 1), (W.Γ (T i) (T (m + n - i)) - W.D T i * W.D T (m + n - i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rcases Int.even_or_odd i with ev | od
    · have u := above i (by omega) ev
      rw [D_zero u, u]; simp
    · have v := above (m + n - i) (by omega) (o.sub_odd od)
      rw [D_zero v, v]; simp
  unfold Shapes.right
  rw [s, a, D_zero (D_zero a), D_zero a, f.even _ (by omega) o]; simp

/-- **No logarithm at any order.** If the number n of dimensions of space is odd, no coefficient of T contains log a. This holds for
    every kinetic term of the shape, every energy of curved space, every order of the factors and every strength of
    gravity. In addition no even positive power occurs. -/
theorem no_logarithm (f : W.Fair n F) (hn : 0 < n) (o : Odd n) (hβ : β ≠ 0) (s : W.Solves n β A A' A'' F T) (m : ℤ) : W.δ (T m) = 0 ∧ (0 < m → Even m → T m = 0) := by
  have key : ∀ k : ℕ, ∀ m : ℤ, n - m ≤ k → W.δ (T m) = 0 ∧ (0 < m → Even m → T m = 0) := fun k => by
    induction k with
    | zero => intro m h; have := s.less m (by push_cast at h; omega); rw [this]; simp
    | succ k ih =>
      intro m h
      have above : ∀ i, m < i → W.δ (T i) = 0 ∧ (0 < i → Even i → T i = 0) := fun i hi => ih i (by push_cast at h; omega)
      have e := s.each (m + n)
      rw [show m + n - n = m by ring] at e
      have c : W.δ (W.D T m) = 0 := by
        have h1 := right_calm (A := A) (A' := A') (A'' := A'') f hn fun i hi => (above i hi).1
        rw [← e, map_smul] at h1
        exact (smul_eq_zero_iff_right hβ).mp h1
      have even : 0 ≤ m → Even m → W.D T m = 0 := fun m0 ev => by
        have h1 := right_odd (A := A) (A' := A') (A'' := A'') f m0 (ev.add_odd o) s.less fun i hi => (above i hi).2 (by omega)
        rw [← e] at h1
        exact (smul_eq_zero_iff_right hβ).mp h1
      rcases eq_or_ne m 0 with rfl | ne
      · refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
        have := even le_rfl Even.zero
        unfold Shapes.D at this; simpa using this
      · have hz : (m : 𝕜) ≠ 0 := by exact_mod_cast ne
        exact ⟨still hz c, fun m0 ev => zero hz (even m0.le ev)⟩
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_max_right (n - m) 0)
  exact key k m (by rw [← hk]; exact le_max_left _ _)

omit [CharZero 𝕜] in
/-- Two series that agree above the power m have the same right side there. -/
theorem right_same {T T' : ℤ → R} (hn : 0 < n) {m : ℤ} (above : ∀ i, m < i → T i = T' i) : W.right n A A' A'' F T (m + n) = W.right n A A' A'' F T' (m + n) := by
  have d : ∀ i, m < i → W.D T i = W.D T' i := fun i hi => by unfold Shapes.D; rw [above i hi]
  have dd : W.D (W.D T) (m + n) = W.D (W.D T') (m + n) := by
    change (_ : 𝕜) • W.D T (m + n) + W.δ (W.D T (m + n)) = (_ : 𝕜) • W.D T' (m + n) + W.δ (W.D T' (m + n))
    rw [d (m + n) (by omega)]
  unfold Shapes.right
  rw [dd, d (m + n) (by omega), above (m + n) (by omega)]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
  rw [d i (by omega), d (m + n - i) (by omega), above i (by omega), above (m + n - i) (by omega)]

/-- **The last coefficient fixes all others.** T 0 is the logarithm of the wave function that is left at late times. -/
theorem unique (f : W.Fair n F) (hn : 0 < n) (o : Odd n) (hβ : β ≠ 0) {T T' : ℤ → R} (s : W.Solves n β A A' A'' F T) (s' : W.Solves n β A A' A'' F T') (h : T 0 = T' 0) : T = T' := by
  have key : ∀ k : ℕ, ∀ m : ℤ, n - m ≤ k → T m = T' m := fun k => by
    induction k with
    | zero => intro m h; rw [s.less m (by push_cast at h; omega), s'.less m (by push_cast at h; omega)]
    | succ k ih =>
      intro m hm
      rcases eq_or_ne m 0 with rfl | ne
      · exact h
      have r := right_same (W := W) (A := A) (A' := A') (A'' := A'') (F := F) hn (m := m) fun i hi => ih i (by push_cast at hm; omega)
      have e := s.each (m + n)
      have e' := s'.each (m + n)
      rw [r, ← e', show m + n - n = m by ring] at e
      have e2 := smul_right_injective R hβ e
      unfold Shapes.D at e2
      rw [(no_logarithm f hn o hβ s m).1, (no_logarithm f hn o hβ s' m).1, add_zero, add_zero] at e2
      exact smul_right_injective R (by exact_mod_cast ne : (m : 𝕜) ≠ 0) e2
  funext m
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_max_right (n - m) 0)
  exact key k m (by rw [← hk]; exact le_max_left _ _)

/-- The series up to the power n - k, one power after the other. -/
noncomputable def build (W : Shapes 𝕜 R) (n : ℤ) (β A A' A'' : 𝕜) (F : ℤ → R) (t : R) : ℕ → ℤ → R
  | 0 => fun _ => 0
  | k + 1 => Function.update (build W n β A A' A'' F t k) (n - (k + 1)) (if n - (k + 1) = 0 then t else (β * ((n - (k + 1) : ℤ) : 𝕜))⁻¹ • W.right n A A' A'' F (build W n β A A' A'' F t k) (n - (k + 1) + n))

/-- **Every wave function can be the last one.** For each t without logarithms there is a solution with T 0 = t. -/
theorem every_end (f : W.Fair n F) (hn : 0 < n) (o : Odd n) (hβ : β ≠ 0) {t : R} (ht : W.δ t = 0) : ∃ T, W.Solves n β A A' A'' F T ∧ T 0 = t := by
  set G := build W n β A A' A'' F t with hG
  have low : ∀ (k : ℕ) (m : ℤ), m < n - k → G k m = 0 := fun k => by
    induction k with
    | zero => intro m _; rfl
    | succ k ih =>
      intro m h
      push_cast at h
      change Function.update (G k) _ _ m = 0
      rw [Function.update_of_ne (by omega)]; exact ih m (by omega)
  have keep : ∀ (k j : ℕ) (m : ℤ), n - k ≤ m → k ≤ j → G j m = G k m := fun k j m h l => by
    induction j, l using Nat.le_induction with
    | base => rfl
    | succ j l ih =>
      change Function.update (G j) _ _ m = _
      rw [Function.update_of_ne (by have : (k : ℤ) ≤ j := by exact_mod_cast l
                                    omega)]; exact ih
  have good : ∀ (k : ℕ) (m : ℤ), W.δ (G k m) = 0 ∧ (0 < m → Even m → G k m = 0) ∧ (n ≤ m → G k m = 0) := fun k => by
    induction k with
    | zero => intro m; exact ⟨map_zero _, fun _ _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      intro m
      change W.δ (Function.update (G k) _ _ m) = 0 ∧ (0 < m → Even m → Function.update (G k) _ _ m = 0) ∧ (n ≤ m → Function.update (G k) _ _ m = 0)
      rcases eq_or_ne m (n - (k + 1)) with e | ne
      · subst e
        rw [Function.update_self]
        refine ⟨?_, fun m0 ev => ?_, fun l => by omega⟩
        · split_ifs
          · exact ht
          · rw [map_smul, right_calm f hn fun i _ => (ih i).1, smul_zero]
        · rw [if_neg m0.ne', right_odd f m0.le (ev.add_odd o) (fun i l => (ih i).2.2 l) fun i l ev' => (ih i).2.1 (by omega) ev', smul_zero]
      · rw [Function.update_of_ne ne]; exact ih m
  set T : ℤ → R := fun m => G (n - m).toNat m with hT
  have same : ∀ (j : ℕ) (m : ℤ), n - m ≤ j → G j m = T m := fun j m h => by
    rcases le_or_gt n m with l | l
    · rw [(good j m).2.2 l, hT]; exact ((good _ m).2.2 l).symm
    · exact keep _ j m (by omega) (by omega)
  have value : ∀ m : ℤ, m < n → T m = if m = 0 then t else (β * (m : 𝕜))⁻¹ • W.right n A A' A'' F T (m + n) := fun m l => by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - m - 1)
    have e : m = n - (k + 1) := by omega
    have h1 : T m = G (k + 1) m := (same (k + 1) m (by push_cast; omega)).symm
    have h2 : G (k + 1) m = if m = 0 then t else (β * (m : 𝕜))⁻¹ • W.right n A A' A'' F (G k) (m + n) := by
      change Function.update (G k) (n - (k + 1)) _ m = _
      rw [← e, Function.update_self]
    rw [h1, h2, right_same hn fun i hi => same k i (by omega)]
  have calm : ∀ m, W.δ (T m) = 0 := fun m => (good _ m).1
  refine ⟨T, ⟨fun m l => (good _ m).2.2 l, fun e => ?_⟩, by rw [value 0 hn, if_pos rfl]⟩
  obtain ⟨m, rfl⟩ : ∃ m, e = m + n := ⟨e - n, by ring⟩
  rw [show m + n - n = m by ring]
  unfold Shapes.D
  rw [calm m, add_zero]
  rcases le_or_gt n m with l | l
  · have z : T m = 0 := (good _ m).2.2 l
    have a : T (m + n) = 0 := (good _ _).2.2 (by omega)
    have r : W.right n A A' A'' F T (m + n) = 0 := by
      unfold Shapes.right
      rw [Finset.sum_eq_zero fun i hi => by have := Finset.mem_Icc.mp hi; omega, a, D_zero (D_zero a), D_zero a, f.less _ (by omega)]; simp
    rw [z, r]; simp
  rcases eq_or_ne m 0 with rfl | ne
  · have r : W.right n A A' A'' F T (0 + n) = 0 := right_odd f le_rfl (by simpa using o) (fun i l => (good _ i).2.2 l) fun i hi ev => (good _ i).2.1 hi ev
    rw [r]; simp
  · have hm : (m : 𝕜) ≠ 0 := by exact_mod_cast ne
    rw [smul_smul]
    nth_rw 1 [value m l]
    rw [if_neg ne, smul_smul, mul_inv_cancel₀ (mul_ne_zero hβ hm), one_smul]

/-- **What grows in three dimensions.** Only one power remains that is not taken out, and it is the first power of the size. Its
    coefficient is the energy of curved space, a real number. So what grows is a phase, and it drops out of all probabilities for the
    shape. -/
theorem three (hβ : β ≠ 0) (s : W.Solves 3 β A A' A'' F T) (f : W.Fair 3 F) : (∀ m, 1 < m → T m = 0) ∧ β • T 1 = F 4 := by
  have h2 : ∀ m, 1 < m → T m = 0 := fun m h => by
    rcases le_or_gt 3 m with l | l
    · exact s.less m l
    · exact (no_logarithm f (by norm_num) (by decide) hβ s m).2 (by omega) (by rw [show m = 2 by omega]; decide)
  refine ⟨h2, ?_⟩
  have e := s.each 4
  unfold Shapes.right at e
  rw [h2 4 (by norm_num), D_zero (D_zero (h2 4 (by norm_num))), D_zero (h2 4 (by norm_num)), show Finset.Icc ((4 : ℤ) - 3 + 1) (3 - 1) = {2} by decide, Finset.sum_singleton,
    show (4 : ℤ) - 2 = 2 by norm_num, D_zero (h2 2 (by norm_num)), h2 2 (by norm_num)] at e
  simpa [Shapes.D, (no_logarithm f (by norm_num) (by decide) hβ s 1).1] using e

/-- **With four dimensions of space there is a logarithm.** The term that does not depend on the size is then driven by
    the energy of curved space, and log a stays unless the two terms on the right cancel. -/
theorem four (hβ : β ≠ 0) (s : W.Solves 4 β A A' A'' F T) (f4 : F 4 = 0) (f5 : F 5 = 0) (f7 : F 7 = 0) (f6 : W.δ (F 6) = 0) :
    T 2 = (2 * β)⁻¹ • F 6 ∧ β • W.δ (T 0) = W.Γ (T 2) (T 2) - (4 : 𝕜) • (T 2 * T 2) := by
  have l := s.less
  have big : ∀ e : ℤ, 4 ≤ e → W.right 4 A A' A'' F T e = ∑ i ∈ Finset.Icc (e - 4 + 1) (4 - 1), (W.Γ (T i) (T (e - i)) - W.D T i * W.D T (e - i)) + F e := fun e h => by
    unfold Shapes.right; rw [l e h, D_zero (D_zero (l e h)), D_zero (l e h)]; simp
  have e7 := s.each 7
  rw [big 7 (by norm_num), f7, show Finset.Icc ((7 : ℤ) - 4 + 1) (4 - 1) = ∅ by decide, Finset.sum_empty, add_zero] at e7
  have t3 : T 3 = 0 := zero (z := (3 : 𝕜)) (by norm_num) (by simpa [Shapes.D] using (smul_eq_zero_iff_right hβ).mp e7)
  have e6 := s.each 6
  rw [big 6 (by norm_num), show Finset.Icc ((6 : ℤ) - 4 + 1) (4 - 1) = {3} by decide, Finset.sum_singleton, show (6 : ℤ) - 3 = 3 by norm_num, D_zero t3, t3] at e6
  have e6' : β • ((2 : 𝕜) • T 2 + W.δ (T 2)) = F 6 := by simpa [Shapes.D] using e6
  have c2 : W.δ (T 2) = 0 := by
    refine still (z := (2 : 𝕜)) (by norm_num) ((smul_eq_zero_iff_right hβ).mp ?_)
    rw [← map_smul, e6', f6]
  rw [c2, add_zero, smul_smul] at e6'
  have e5 := s.each 5
  rw [big 5 (by norm_num), f5, show Finset.Icc ((5 : ℤ) - 4 + 1) (4 - 1) = {2, 3} by decide, Finset.sum_pair (by norm_num), show (5 : ℤ) - 2 = 3 by norm_num, show (5 : ℤ) - 3 = 2 by norm_num, D_zero t3, t3] at e5
  have d1 : W.D T 1 = 0 := by simpa [hβ] using e5
  have t1 : T 1 = 0 := zero (z := (1 : 𝕜)) one_ne_zero (by simpa [Shapes.D] using d1)
  have e4 := s.each 4
  rw [big 4 (by norm_num), f4, show Finset.Icc ((4 : ℤ) - 4 + 1) (4 - 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num), show (4 : ℤ) - 1 = 3 by norm_num, show (4 : ℤ) - 2 = 2 by norm_num,
    show (4 : ℤ) - 3 = 1 by norm_num, D_zero t3, D_zero t1, t3, t1] at e4
  constructor
  · rw [← e6', smul_smul, mul_comm 2 β, inv_mul_cancel₀ (mul_ne_zero hβ two_ne_zero), one_smul]
  · have : β • W.δ (T 0) = W.Γ (T 2) (T 2) - W.D T 2 * W.D T 2 := by simpa [Shapes.D] using e4
    rw [this]; unfold Shapes.D; rw [c2]
    simp only [add_zero, smul_mul_smul_comm]; norm_num

/-- The left side of the constraint itself at the power e, for the whole series S. V is the energy without waves, with empty space in it. -/
def Shapes.constraint (W : Shapes 𝕜 R) (n : ℤ) (J κ p : 𝕜) (V S : ℤ → R) (e : ℤ) : R :=
  (J * κ) • (W.D (W.D S) e + p • W.D S e - W.Δ (S e)) + ∑ i ∈ Finset.Icc (e - n) n, (W.Γ (S i) (S (e - i)) - W.D S i * W.D S (e - i)) + V e

omit [CharZero 𝕜] in
/-- **The background and the one logarithm.** S is b aⁿ, a number c times κ log a, and T. The constraint for S is the one for T if c has the
    value below. The first part of c is the usual factor in front of the wave. The second part has the energy ε of the
    matter, and it is the time of the matter. -/
theorem taken_out (W : Shapes 𝕜 R) (hn : 0 < n) {ℓ : R} (dℓ : W.δ ℓ = 1) (Δℓ : W.Δ ℓ = 0) (Γℓ : ∀ x, W.Γ ℓ x = 0 ∧ W.Γ x ℓ = 0) (Δ1 : W.Δ 1 = 0) (Γ1 : ∀ x, W.Γ 1 x = 0 ∧ W.Γ x 1 = 0)
    {J κ p b ε c : 𝕜} (hc : 2 * κ * c = J * κ * (n + p) + ε) (less : ∀ m, n ≤ m → T m = 0) (e : ℤ) :
    W.constraint n J κ p (fun e => F e + (if e = 2 * n then ((n * b) ^ 2) • 1 else 0) + if e = n then (n * b * ε) • 1 else 0) (fun m => T m + (if m = n then b • 1 else 0) + if m = 0 then (κ * c) • ℓ else 0) e =
      W.right n (J * κ) (J * κ * p - 2 * κ * c) (-(J * κ)) (fun e => F e + if e = 0 then (J * κ ^ 2 * p * c - (κ * c) ^ 2) • 1 else 0) T e - (2 * b * n) • W.D T (e - n) := by
  have d1 : W.δ 1 = 0 := by have := W.mul 1 1; simpa using this
  set S : ℤ → R := fun m => T m + (if m = n then b • 1 else 0) + if m = 0 then (κ * c) • ℓ else 0 with hS
  set x : ℤ → R := fun m => (if m = n then (n * b) • 1 else 0) + if m = 0 then (κ * c) • 1 else 0 with hx
  have dS : ∀ m, W.D S m = W.D T m + x m := fun m => by
    simp only [Shapes.D, hS, hx, map_add]
    rcases eq_or_ne m n with rfl | h1
    · simp [hn.ne', d1, smul_smul]; module
    · rcases eq_or_ne m 0 with rfl | h2
      · simp [h1, dℓ]
      · simp [h1, h2]
  have dx : ∀ m : ℤ, (m : 𝕜) • x m + W.δ (x m) = (if m = n then (n * (n * b)) • 1 else 0) := fun m => by
    simp only [hx]
    rcases eq_or_ne m n with rfl | h1
    · simp [hn.ne', d1, smul_smul]
    · rcases eq_or_ne m 0 with rfl | h2
      · simp [h1, d1]
      · simp [h1, h2]
  have ddS : W.D (W.D S) e = W.D (W.D T) e + if e = n then (n * (n * b)) • 1 else 0 := by
    rw [← dx e]; change (e : 𝕜) • W.D S e + W.δ (W.D S e) = (e : 𝕜) • W.D T e + W.δ (W.D T e) + _
    rw [dS, map_add, smul_add]; abel
  have ΔS : W.Δ (S e) = W.Δ (T e) := by
    simp only [hS, map_add]; split_ifs <;> simp [Δℓ, Δ1]
  have ΓS : ∀ i j, W.Γ (S i) (S j) = W.Γ (T i) (T j) := fun i j => by
    simp only [hS, map_add, LinearMap.add_apply]; split_ifs <;> simp [Γℓ, Γ1]
  have u : ∀ m, n ≤ m → W.D T m = 0 := fun m h => D_zero (less m h)
  have s1 : ∑ i ∈ Finset.Icc (e - n) n, (W.Γ (T i) (T (e - i)) - W.D T i * W.D T (e - i)) = ∑ i ∈ Finset.Icc (e - n + 1) (n - 1), (W.Γ (T i) (T (e - i)) - W.D T i * W.D T (e - i)) := by
    refine (Finset.sum_subset (fun i hi => ?_) fun i hi no => ?_).symm
    · rw [Finset.mem_Icc] at hi ⊢; omega
    · rw [Finset.mem_Icc] at hi no
      rcases le_or_gt n i with h | h
      · rw [u i h, less i h]; simp
      · rw [u (e - i) (by omega), less (e - i) (by omega)]; simp
  have pick : ∀ (g : ℤ → R), ∑ i ∈ Finset.Icc (e - n) n, x i * g (e - i) = (if e ≤ 2 * n then (n * b) • g (e - n) else 0) + if e ≤ n then (κ * c) • g e else 0 := fun g => by
    simp only [hx, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Icc, smul_mul_assoc, one_mul, sub_zero]
    congr 1
    · exact if_congr (by omega) rfl rfl
    · exact if_congr (by omega) rfl rfl
  have s2 : ∑ i ∈ Finset.Icc (e - n) n, x i * W.D T (e - i) = (n * b) • W.D T (e - n) + (κ * c) • W.D T e := by
    rw [pick]; congr 1
    · split_ifs with h
      · rfl
      · rw [u _ (by omega), smul_zero]
    · split_ifs with h
      · rfl
      · rw [u _ (by omega), smul_zero]
  have s3 : ∑ i ∈ Finset.Icc (e - n) n, W.D T i * x (e - i) = ∑ i ∈ Finset.Icc (e - n) n, x i * W.D T (e - i) := by
    refine Finset.sum_nbij' (fun i => e - i) (fun i => e - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i _; ring
    · intro i _; ring
    · intro i _; rw [show e - (e - i) = i by ring, mul_comm]
  have s4 : ∑ i ∈ Finset.Icc (e - n) n, x i * x (e - i) = (if e = 2 * n then ((n * b) ^ 2) • 1 else 0) + (if e = n then (2 * (n * b * (κ * c))) • 1 else 0) + if e = 0 then ((κ * c) ^ 2) • 1 else 0 := by
    rw [pick]
    simp only [hx]
    rcases eq_or_ne e (2 * n) with h | h1
    · subst h; simp [hn.ne', show ¬ 2 * n ≤ n by omega, show 2 * n - n = n by ring, show ¬ 2 * n = n by omega, smul_smul, sq]
    · rcases eq_or_ne e n with h | h2
      · subst h; simp [hn.ne', hn.ne, show e ≤ 2 * e by omega, show ¬ e = 2 * e by omega, smul_smul]; module
      · rcases eq_or_ne e 0 with h | h3
        · subst h; simp [hn.le, hn.ne', hn.ne, h1, show ¬ -n = n by omega, smul_smul, sq]
        · simp [h1, h2, h3, show ¬ e - n = n by omega, show ¬ e - n = 0 by omega]
  have sum : ∑ i ∈ Finset.Icc (e - n) n, (W.Γ (S i) (S (e - i)) - W.D S i * W.D S (e - i)) =
      ∑ i ∈ Finset.Icc (e - n + 1) (n - 1), (W.Γ (T i) (T (e - i)) - W.D T i * W.D T (e - i)) - (2 : 𝕜) • ((n * b) • W.D T (e - n) + (κ * c) • W.D T e)
        - ((if e = 2 * n then ((n * b) ^ 2) • 1 else 0) + (if e = n then (2 * (n * b * (κ * c))) • 1 else 0) + if e = 0 then ((κ * c) ^ 2) • 1 else 0) := by
    have two : (2 : 𝕜) • ((n * b) • W.D T (e - n) + (κ * c) • W.D T e) = ∑ i ∈ Finset.Icc (e - n) n, x i * W.D T (e - i) + ∑ i ∈ Finset.Icc (e - n) n, W.D T i * x (e - i) := by rw [s3, s2, two_smul]
    rw [← s1, ← s4, two, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ΓS, dS, dS]; ring
  unfold Shapes.constraint Shapes.right
  rw [sum, ddS, dS, ΔS]
  have k : (n * b * (2 * κ * c)) • (1 : R) = (n * b * (J * κ * (n + p) + ε)) • (1 : R) := by rw [hc]
  simp only [hx]
  rcases eq_or_ne e n with h | h2
  · subst h
    simp only [if_true, if_neg hn.ne', show ¬ e = 2 * e by omega, if_false]
    linear_combination (norm := module) (-1 : 𝕜) • k
  · rcases eq_or_ne e 0 with h | h3
    · subst h; simp only [if_neg h2, if_true, show ¬ (0 : ℤ) = 2 * n by omega, if_false]; module
    · simp only [if_neg h2, if_neg h3]; split_ifs <;> module

/-- **The constraint itself has one logarithm.** Let a series S in powers of the size, with the background b aⁿ, solve the whole constraint. If n is odd, the
    only logarithm in S is κ c log a, at every order. -/
theorem only_time (W : Shapes 𝕜 R) (hn : 0 < n) (o : Odd n) {ℓ : R} (dℓ : W.δ ℓ = 1) (Δℓ : W.Δ ℓ = 0) (Γℓ : ∀ x, W.Γ ℓ x = 0 ∧ W.Γ x ℓ = 0) (Δ1 : W.Δ 1 = 0) (Γ1 : ∀ x, W.Γ 1 x = 0 ∧ W.Γ x 1 = 0)
    {J κ p b ε c : 𝕜} (hb : b ≠ 0) (hc : 2 * κ * c = J * κ * (n + p) + ε) (f : W.Fair n F) {S : ℤ → R} (top : S n = b • 1) (less : ∀ m, n < m → S m = 0)
    (s : ∀ e, W.constraint n J κ p (fun e => F e + (if e = 2 * n then ((n * b) ^ 2) • 1 else 0) + if e = n then (n * b * ε) • 1 else 0) S e = 0) (m : ℤ) :
    W.δ (S m) = if m = 0 then (κ * c) • 1 else 0 := by
  have d1 : W.δ 1 = 0 := by have := W.mul 1 1; simpa using this
  set T : ℤ → R := fun m => S m - (if m = n then b • 1 else 0) - if m = 0 then (κ * c) • ℓ else 0 with hT
  have back : S = fun m => T m + (if m = n then b • 1 else 0) + if m = 0 then (κ * c) • ℓ else 0 := by funext m; simp only [hT]; abel
  have lt : ∀ m, n ≤ m → T m = 0 := fun m h => by
    simp only [hT]
    rcases eq_or_ne m n with rfl | h1
    · simp [top, hn.ne']
    · simp [h1, less m (by omega), show m ≠ 0 by omega]
  have fair : W.Fair n (fun e => F e + if e = 0 then (J * κ ^ 2 * p * c - (κ * c) ^ 2) • 1 else 0) := by
    refine ⟨fun e => ?_, fun e h => ?_, fun e h od => ?_⟩
    · rw [map_add, f.calm]; split_ifs <;> simp [d1]
    · rw [f.less e h, if_neg (by omega), add_zero]
    · rw [f.even e h od, if_neg (by omega), add_zero]
  have sol : W.Solves n (2 * b * n) (J * κ) (J * κ * p - 2 * κ * c) (-(J * κ)) (fun e => F e + if e = 0 then (J * κ ^ 2 * p * c - (κ * c) ^ 2) • 1 else 0) T := by
    refine ⟨lt, fun e => ?_⟩
    have := s e
    rw [back, taken_out W hn dℓ Δℓ Γℓ Δ1 Γ1 hc lt e] at this
    exact (sub_eq_zero.mp this).symm
  have hβ : 2 * b * (n : 𝕜) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) (by exact_mod_cast hn.ne')
  have q := (no_logarithm fair hn o hβ sol m).1
  rw [back]; simp only [map_add, q]
  split_ifs <;> simp [d1, dℓ]

/-- **Every kinetic term made of derivatives is allowed.** The d j are derivatives by the shape of space, and g and b may be any functions of
    the shape. For a homogeneous space this is the kinetic term of general relativity. -/
def of_derivatives {ι : Type*} [Fintype ι] (δ : Derivation 𝕜 R R) (d : ι → Derivation 𝕜 R R) (g : ι → ι → R) (b : ι → R) (com : ∀ j x, δ (d j x) = d j (δ x)) (hg : ∀ i j, δ (g i j) = 0) (hb : ∀ j, δ (b j) = 0)
    (ends : ∀ x, ∃ k : ℕ, ((δ : R →ₗ[𝕜] R) ^ k) x = 0) : Shapes 𝕜 R where
  δ := δ
  Δ := ∑ i, ∑ j, (LinearMap.mulLeft 𝕜 (g i j)) ∘ₗ (d i : R →ₗ[𝕜] R) ∘ₗ (d j : R →ₗ[𝕜] R) + ∑ j, (LinearMap.mulLeft 𝕜 (b j)) ∘ₗ (d j : R →ₗ[𝕜] R)
  Γ := ∑ i, ∑ j, (LinearMap.mul 𝕜 R).compl₁₂ ((LinearMap.mulLeft 𝕜 (g i j)) ∘ₗ (d i : R →ₗ[𝕜] R)) (d j : R →ₗ[𝕜] R)
  mul x y := by change δ (x * y) = δ x * y + x * δ y; rw [δ.leibniz]; simp only [smul_eq_mul]; ring
  swap x := by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_add, map_sum, Derivation.coeFn_coe, δ.leibniz, com, hg, hb, smul_eq_mul, mul_zero, add_zero]
  form x y := by
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply', map_sum, Derivation.coeFn_coe, δ.leibniz, com, hg, smul_eq_mul, mul_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  ends := ends

/-- Polynomials in log a have finitely many powers. -/
theorem logs_end {S : Type*} [CommRing S] (p : Polynomial S) : ∃ k : ℕ, (Polynomial.derivative^[k]) p = 0 := ⟨_, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩

#print axioms still
#print axioms no_logarithm
#print axioms unique
#print axioms every_end
#print axioms three
#print axioms four
#print axioms taken_out
#print axioms only_time
#print axioms of_derivatives
#print axioms logs_end
end Orders
