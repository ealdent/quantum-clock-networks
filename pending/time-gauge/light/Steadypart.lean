import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic

/- **A part of the matter that is given by sums of overtones of the wave does not move.** This file contains only algebra. `B / q` is a projection whose numbers are fractions of polynomials in the turning wave `X`. It moves by Schrödinger's equation with the energy `h` and the coupling `d` (`Part`). No quantity that `d` conserves has the square zero, except zero itself (`Sharp`). Then the projection is a fixed matrix, and both `h` and `d` conserve it (`steady`). The reason: `q` cannot have a root that `B` does not have, so the roots can be taken out one by one. The largest power of `X` that is left commutes with `d` and has the square zero, so it is zero. -/
namespace Steadypart
open Polynomial Matrix

variable {ι : Type*} [Fintype ι]

/-- Energy and force together, times `X`. The letter `X` stands for the turning wave. -/
noncomputable def whole (h d : Matrix ι ι ℂ) (σ : ℂ) : Matrix ι ι ℂ[X] := (X : ℂ[X]) • h.map C + (C σ * (X ^ 2 + 1)) • d.map C

/-- The matrix `B / q` is a projection, and it moves by Schrödinger's equation. -/
structure Part (h d : Matrix ι ι ℂ) (f σ : ℂ) (q : ℂ[X]) (B : Matrix ι ι ℂ[X]) : Prop where
  some : q ≠ 0
  twice : B * B = q • B
  moves : (C f * X ^ 2 * derivative q) • B = q • ((C f * X ^ 2) • B.map derivative + (whole h d σ * B - B * whole h d σ))

/-- No quantity that `d` conserves has the square zero, except zero itself. -/
def Sharp (d : Matrix ι ι ℂ) : Prop := ∀ A : Matrix ι ι ℂ, A * d = d * A → A * A = 0 → A = 0

omit [Fintype ι] in
theorem whole_eval (h d : Matrix ι ι ℂ) (σ a : ℂ) : (whole h d σ).map (evalRingHom a) = a • h + (σ * (a ^ 2 + 1)) • d := by
  ext i j
  simp [whole]
  ring

omit [Fintype ι] in
theorem scaled {R : Type*} [CommRing R] [IsDomain R] {a : R} (a0 : a ≠ 0) {A B : Matrix ι ι R} (e : a • A = a • B) : A = B := by
  ext i j
  have k := congrFun (congrFun e i) j
  simp only [smul_apply, smul_eq_mul] at k
  exact mul_left_cancel₀ a0 k

omit [Fintype ι] in
theorem at_point {q : ℂ[X]} {A : Matrix ι ι ℂ[X]} (a : ℂ) : (q • A).map (evalRingHom a) = q.eval a • A.map (evalRingHom a) := by
  ext i j
  simp

variable {h d : Matrix ι ι ℂ} {f σ : ℂ} {q : ℂ[X]} {B : Matrix ι ι ℂ[X]}

/-- At a root of `q` that is not zero, `B` is zero. -/
theorem Part.root (p : Part h d f σ q B) (f0 : f ≠ 0) {a : ℂ} (a0 : a ≠ 0) (ha : q.IsRoot a) : B.map (evalRingHom a) = 0 := by
  obtain ⟨r, hr, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q p.some a
  have m0 : 0 < q.rootMultiplicity a := (rootMultiplicity_pos p.some).mpr ha
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  rw [hm] at hr
  have ra : r.eval a ≠ 0 := fun z => nd (dvd_iff_isRoot.mpr z)
  have k := p.moves
  set R := (C f * X ^ 2) • B.map derivative + (whole h d σ * B - B * whole h d σ)
  have e1 : C f * X ^ 2 * derivative q = (X - C a) ^ m * (C f * X ^ 2 * (((m : ℂ[X]) + 1) * r + (X - C a) * derivative r)) := by
    rw [hr, derivative_mul, derivative_pow_succ, derivative_sub, derivative_X, derivative_C, map_add, map_natCast, map_one, Nat.succ_eq_add_one, pow_succ]
    ring
  have e2 : q = (X - C a) ^ m * ((X - C a) * r) := by rw [← mul_assoc, ← pow_succ]; exact hr
  rw [e1, e2, MulAction.mul_smul, MulAction.mul_smul ((X - C a) ^ m)] at k
  have k2 := congrArg (fun A => A.map (evalRingHom a)) (scaled (pow_ne_zero m (X_sub_C_ne_zero a)) k)
  simp only [at_point] at k2
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_smul, eval_add, eval_pow, eval_natCast, eval_one, add_zero] at k2
  refine (smul_eq_zero.mp k2).resolve_left ?_
  have : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  exact mul_ne_zero (mul_ne_zero f0 (pow_ne_zero 2 a0)) (mul_ne_zero this ra)

/-- If zero is a root of `q`, then `B` is zero there as well. -/
theorem Part.zero (p : Part h d f σ q B) (σ0 : σ ≠ 0) (sharp : Sharp d) (ha : q.IsRoot 0) : B.map (evalRingHom 0) = 0 := by
  obtain ⟨r, hr, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q p.some 0
  set m := q.rootMultiplicity 0
  have ra : r.eval 0 ≠ 0 := fun z => nd (dvd_iff_isRoot.mpr z)
  rw [C_0, sub_zero] at hr
  have k := p.moves
  have e1 : C f * X ^ 2 * derivative q = X ^ m * (C f * X * ((m : ℂ[X]) * r + X * derivative r)) := by
    rw [hr, derivative_mul, derivative_X_pow, map_natCast]
    rcases m with _ | m
    · simp; ring
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [e1, hr, MulAction.mul_smul, MulAction.mul_smul (X ^ m)] at k
  have k2 := congrArg (fun A => A.map (evalRingHom 0)) (scaled (pow_ne_zero m X_ne_zero) k)
  simp only [at_point] at k2
  have l : (((C f * X ^ 2) • B.map derivative + (whole h d σ * B - B * whole h d σ)).map (evalRingHom 0)) = σ • (d * B.map (evalRingHom 0) - B.map (evalRingHom 0) * d) := by
    rw [Matrix.map_add _ (map_add _), at_point, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, whole_eval]
    simp [smul_sub]
  rw [l] at k2
  simp only [eval_mul, eval_X, eval_C, mul_zero, zero_mul, zero_smul] at k2
  have k3 := (smul_eq_zero.mp ((smul_eq_zero.mp k2.symm).resolve_left ra)).resolve_left σ0
  refine sharp _ (sub_eq_zero.mp k3).symm ?_
  have t := congrArg (fun A => A.map (evalRingHom 0)) p.twice
  simp only [at_point] at t
  rw [Matrix.map_mul, ha.eq_zero, zero_smul] at t
  exact t

/-- If `q` is a number, then `B` has no letter `X` in it. -/
theorem Part.flat (p : Part h d f σ q B) (σ0 : σ ≠ 0) (sharp : Sharp d) {c : ℂ} (hc : q = C c) : ∃ b : Matrix ι ι ℂ, B = b.map C ∧ b * h = h * b ∧ b * d = d * b := by
  have c0 : c ≠ 0 := fun z => p.some (by rw [hc, z, C_0])
  have k : (C f * X ^ 2) • B.map derivative + (whole h d σ * B - B * whole h d σ) = 0 := by
    have k := p.moves
    rw [hc, derivative_C, mul_zero, zero_smul] at k
    exact (smul_eq_zero.mp k.symm).resolve_left (C_ne_zero.mpr c0)
  set b : ℕ → Matrix ι ι ℂ := fun n => B.map fun x => x.coeff n with hb
  have left : ∀ (A : Matrix ι ι ℂ) n, (A.map C * B).map (fun x => x.coeff n) = A * b n := fun A n => by
    ext i j
    simp [Matrix.mul_apply, finset_sum_coeff, hb]
  have right : ∀ (A : Matrix ι ι ℂ) n, (B * A.map C).map (fun x => x.coeff n) = b n * A := fun A n => by
    ext i j
    simp [Matrix.mul_apply, finset_sum_coeff, hb]
  have shape : whole h d σ * B - B * whole h d σ = (X : ℂ[X]) • (h.map C * B - B * h.map C) + (C σ * (X ^ 2 + 1)) • (d.map C * B - B * d.map C) := by
    rw [whole]
    generalize C σ * ((X : ℂ[X]) ^ 2 + 1) = g
    rw [Matrix.add_mul, Matrix.mul_add, smul_mul, smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_sub, smul_sub]
    abel
  rw [shape] at k
  have next : ∀ n : ℕ, (f * ((n : ℂ) + 2 - 1)) • b (n + 1) + (h * b (n + 1) - b (n + 1) * h) + σ • (d * b n - b n * d) + σ • (d * b (n + 2) - b (n + 2) * d) = 0 := fun n => by
    ext i j
    have e := congrArg (fun x => x.coeff (n + 2)) (congrFun (congrFun k i) j)
    have l1 := congrFun (congrFun (left h (n + 1)) i) j
    have r1 := congrFun (congrFun (right h (n + 1)) i) j
    have l2 := congrFun (congrFun (left d n) i) j
    have r2 := congrFun (congrFun (right d n) i) j
    have l3 := congrFun (congrFun (left d (n + 2)) i) j
    have r3 := congrFun (congrFun (right d (n + 2)) i) j
    simp only [map_apply] at l1 r1 l2 r2 l3 r3
    simp only [add_apply, smul_apply, smul_eq_mul, sub_apply, map_apply, zero_apply, coeff_zero, coeff_add, mul_assoc, coeff_C_mul, add_mul, one_mul, coeff_X_pow_mul, coeff_derivative, show n + 2 = (n + 1) + 1 from rfl, coeff_X_mul] at e
    rw [coeff_sub, coeff_sub, coeff_sub, l1, r1, l2, r2, l3, r3] at e
    have bb : b (n + 1) i j = (B i j).coeff (n + 1) := rfl
    simp only [add_apply, smul_apply, smul_eq_mul, sub_apply, zero_apply]
    rw [bb]
    linear_combination e
  have low : d * b 0 - b 0 * d = 0 := by
    ext i j
    have e := congrArg (fun x => x.coeff 0) (congrFun (congrFun k i) j)
    have l2 := congrFun (congrFun (left d 0) i) j
    have r2 := congrFun (congrFun (right d 0) i) j
    simp only [map_apply] at l2 r2
    simp only [add_apply, smul_apply, smul_eq_mul, sub_apply, map_apply, zero_apply, coeff_zero, coeff_add, mul_assoc, mul_coeff_zero, coeff_X_zero, coeff_X_pow, coeff_one, coeff_sub, l2, r2] at e
    simp only [sub_apply, zero_apply]
    have : σ * ((d * b 0) i j - (b 0 * d) i j) = 0 := by simpa using e
    exact (mul_eq_zero.mp this).resolve_left σ0
  -- the largest power
  have none : ∀ n, 1 ≤ n → b n = 0 := by
    by_contra no
    push_neg at no
    obtain ⟨n₁, h1, h2⟩ := no
    set D := Finset.univ.sup fun x : ι × ι => (B x.1 x.2).natDegree with hD
    have big : ∀ n, D < n → b n = 0 := fun n hn => by
      ext i j
      exact coeff_eq_zero_of_natDegree_lt ((Finset.le_sup (f := fun x : ι × ι => (B x.1 x.2).natDegree) (Finset.mem_univ (i, j))).trans_lt hn)
    classical
    have hle : n₁ ≤ D := not_lt.mp fun lt => h2 (big _ lt)
    set n := Nat.findGreatest (fun n => b n ≠ 0) D with hn
    have bn : b n ≠ 0 := Nat.findGreatest_spec (P := fun n => b n ≠ 0) hle h2
    have n1 : 1 ≤ n := h1.trans (Nat.le_findGreatest hle h2)
    have above : ∀ m, n < m → b m = 0 := fun m hm => by
      rcases le_or_gt m D with le | lt
      · by_contra z
        exact absurd (Nat.le_findGreatest (P := fun n => b n ≠ 0) le z) (not_le.mpr hm)
      · exact big m lt
    have e := next n
    rw [above (n + 1) (by omega), above (n + 2) (by omega)] at e
    simp only [smul_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at e
    have com := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left σ0)
    refine bn (sharp _ com.symm ?_)
    ext i j
    have t := congrArg (fun x => x.coeff (n + n)) (congrFun (congrFun p.twice i) j)
    rw [hc] at t
    simp only [smul_apply, smul_eq_mul, coeff_C_mul, Matrix.mul_apply, finset_sum_coeff] at t
    have z : (B i j).coeff (n + n) = 0 := congrFun (congrFun (above (n + n) (by omega)) i) j
    rw [z, mul_zero] at t
    rw [zero_apply, Matrix.mul_apply, ← t]
    refine Finset.sum_congr rfl fun l _ => ?_
    have dg : ∀ i j, (B i j).natDegree ≤ n := fun i j => natDegree_le_iff_coeff_eq_zero.mpr fun m hm => congrFun (congrFun (above m hm) i) j
    exact (coeff_mul_add_eq_of_natDegree_le (dg i l) (dg l j)).symm
  refine ⟨b 0, ?_, ?_, (sub_eq_zero.mp low).symm⟩
  · ext i j n
    rcases n with _ | n
    · simp [hb]
    · rw [map_apply, coeff_C_succ]
      exact congrFun (congrFun (none (n + 1) (by omega)) i) j
  · have k1 : (X : ℂ[X]) • ((h.map C * B - B * h.map C)) + (C σ * (X ^ 2 + 1)) • (d.map C * B - B * d.map C) = (0 : Matrix ι ι ℂ[X]) := by
      refine Eq.trans ?_ k
      have : B.map derivative = 0 := by
        ext i j n
        rw [map_apply, coeff_derivative, zero_apply, coeff_zero]
        have : (B i j).coeff (n + 1) = 0 := congrFun (congrFun (none (n + 1) (by omega)) i) j
        rw [this, zero_mul]
      rw [this, smul_zero, zero_add]
    ext i j
    have e := congrArg (fun x => x.coeff 1) (congrFun (congrFun k1 i) j)
    have l1 := congrFun (congrFun (left h 0) i) j
    have r1 := congrFun (congrFun (right h 0) i) j
    have l2 := congrFun (congrFun (left d 1) i) j
    have r2 := congrFun (congrFun (right d 1) i) j
    simp only [map_apply] at l1 r1 l2 r2
    rw [none 1 le_rfl] at l2 r2
    have sq : ∀ x : ℂ[X], (X ^ 2 * x).coeff 1 = 0 := fun x => by rw [coeff_X_pow_mul']; simp
    have up : ∀ x : ℂ[X], (X * x).coeff 1 = x.coeff 0 := fun x => coeff_X_mul x 0
    simp only [add_apply, smul_apply, smul_eq_mul, sub_apply, zero_apply, coeff_zero, coeff_add, mul_assoc, coeff_C_mul, add_mul, one_mul, sq, up, coeff_sub, l1, r1, l2, r2, mul_zero, zero_mul, sub_zero, add_zero] at e
    exact (sub_eq_zero.mp e).symm

/-- A common root can be taken out. -/
theorem Part.less {a : ℂ} {q₁ : ℂ[X]} {B₁ : Matrix ι ι ℂ[X]} (p : Part h d f σ ((X - C a) * q₁) ((X - C a) • B₁)) : Part h d f σ q₁ B₁ where
  some := fun z => p.some (by rw [z, mul_zero])
  twice := by
    have k := p.twice
    have x0 := X_sub_C_ne_zero a
    rw [smul_mul, mul_smul_comm, smul_smul, smul_smul, mul_right_comm, MulAction.mul_smul _ q₁] at k
    exact scaled (mul_ne_zero x0 x0) k
  moves := by
    have k := p.moves
    have x0 := X_sub_C_ne_zero a
    have e : ((X - C a) • B₁).map derivative = B₁ + (X - C a) • B₁.map derivative := by
      ext1 i j
      simp [derivative_mul]
    refine scaled (mul_ne_zero x0 x0) ?_
    rw [e, derivative_mul, derivative_sub, derivative_X, derivative_C, mul_smul_comm, smul_mul, ← smul_sub] at k
    ext1 i j
    have k' := congrFun (congrFun k i) j
    simp only [smul_apply, smul_eq_mul, add_apply] at k' ⊢
    linear_combination k'

/-- **Such a part does not move.** It is a fixed matrix, and both `h` and `d` conserve it. -/
theorem steady (f0 : f ≠ 0) (σ0 : σ ≠ 0) (sharp : Sharp d) (p : Part h d f σ q B) : ∃ c : Matrix ι ι ℂ, B = q • c.map C ∧ c * h = h * c ∧ c * d = d * c := by
  induction hn : q.natDegree generalizing q B with
  | zero =>
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hn
    have c0 : c ≠ 0 := fun z => p.some (by rw [← hc, z, C_0])
    obtain ⟨b, hb, bh, bd⟩ := p.flat σ0 sharp hc.symm
    refine ⟨c⁻¹ • b, ?_, by rw [smul_mul, bh, mul_smul_comm], by rw [smul_mul, bd, mul_smul_comm]⟩
    ext1 i j
    rw [hb, ← hc]
    simp only [map_apply, smul_apply, smul_eq_mul, ← C_mul]
    rw [mul_inv_cancel_left₀ c0]
  | succ n ih =>
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree p.some, hn]; exact_mod_cast n.succ_ne_zero)
    have z : B.map (evalRingHom a) = 0 := by
      by_cases a0 : a = 0
      · subst a0; exact p.zero σ0 sharp ha
      · exact p.root f0 a0 ha
    obtain ⟨q₁, hq⟩ := dvd_iff_isRoot.mpr ha
    have hB : ∀ i j, ∃ r, B i j = (X - C a) * r := fun i j => dvd_iff_isRoot.mpr (congrFun (congrFun z i) j)
    choose B₁ hB₁ using hB
    have eB : B = (X - C a) • Matrix.of B₁ := by ext1 i j; exact hB₁ i j
    rw [hq, eB] at p
    have p1 := p.less
    have dg : q₁.natDegree = n := by
      have := natDegree_mul (X_sub_C_ne_zero a) p1.some
      rw [← hq, hn, natDegree_X_sub_C] at this
      omega
    obtain ⟨c, hc, ch, cd⟩ := ih p1 dg
    exact ⟨c, by rw [eB, hc, smul_smul, ← hq], ch, cd⟩

#print axioms whole_eval
#print axioms scaled
#print axioms at_point
#print axioms Part.root
#print axioms Part.zero
#print axioms Part.flat
#print axioms Part.less
#print axioms steady
end Steadypart
