import Evenwarm
import Inquanta

/- **The atom with two levels.** This file writes out for one atom what `Evenmix` says for any matter: light leaves no part of the atom alone (`atom_whole`), and if hardly anything moves, then the chance of the upper level is nearly one half (`atom_tells`, `atom_half`). An atom in thermal equilibrium has to move in light (`warm_atom`). -/
namespace Evenatom
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)
open Stored (same at_add at_smul)
open Lawstands (Two level level_one level_inner)
open Movedatom (upper)
open Inquanta (flip flip_at flip_sym upper_at upper_sym two_norm)
open Evenmix
open Evenwarm (warm warm_moves)

section atom

theorem two_sub (v w : Two) (b : Bool) : (v - w) b = v b - w b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ w, at_add, at_smul, neg_one_smul, sub_eq_add_neg]

theorem none_at (b : Bool) : (0 : Two) b = 0 := by
  have := at_smul (0 : ℂ) (0 : Two) b
  rwa [zero_smul, zero_smul] at this

/-- A number can be taken out of a product, on the left and on the right. -/
theorem num_left {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (c : ℂ) (X Y : Q →L[ℂ] Q) : (c • X) * Y = c • (X * Y) := smul_mul_assoc c X Y

theorem num_right {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (c : ℂ) (X Y : Q →L[ℂ] Q) : X * (c • Y) = c • (X * Y) := mul_smul_comm c X Y

theorem level_at (b c : Bool) : level b c = if c = b then 1 else 0 := Inquanta.level_at b c

/-- The third quantity of the atom, which goes with `flip` and `upper`. -/
noncomputable def side : Two →L[ℂ] Two := Complex.I • (step (level true) (level false) - step (level false) (level true))

theorem side_at (v : Two) (b : Bool) : side v b = (if b then -Complex.I else Complex.I) * v (!b) := by
  rw [side, ContinuousLinearMap.smul_apply, at_smul, ContinuousLinearMap.sub_apply, two_sub, step_at, step_at, at_smul, at_smul, level_at, level_at, Inquanta.level_in, Inquanta.level_in]
  cases b <;> simp

theorem side_sym : adjoint side = side := ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => by
  rw [adjoint_inner_right, side, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, step_at, step_at, step_at, step_at, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_conj_symm, inner_conj_symm, Complex.conj_I]
  ring

theorem side_small : ‖side‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (le_of_eq ?_)
  rw [two_norm, two_norm v, side_at, side_at]
  simp [add_comm]

/-- **What the light changes in `side` is the level of the atom.** -/
theorem flip_side (a : ℝ) : flip a * side - side * flip a = (2 * a * Complex.I) • ((2 : ℂ) • upper - 1) := ContinuousLinearMap.ext fun v => same fun b => by
  rw [ContinuousLinearMap.sub_apply, two_sub, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, flip_at, side_at, side_at, flip_at, ContinuousLinearMap.smul_apply, at_smul, ContinuousLinearMap.sub_apply, two_sub, ContinuousLinearMap.smul_apply, at_smul, upper_at, ContinuousLinearMap.one_apply]
  cases b <;> simp <;> ring

/-- **The atom tells how far it is from even chances.** The mean of this one change is `2 |a|` times the distance of the two chances. -/
theorem atom_tells (ω : (Two →L[ℂ] Two) →ₗ[ℂ] ℂ) (one : ω 1 = 1) (a : ℝ) : ‖ω (flip a * side - side * flip a)‖ = 2 * |a| * ‖2 * ω upper - 1‖ := by
  rw [flip_side, map_smul, map_sub, map_smul, one, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one, Complex.norm_ofNat]

/-- The same as a bound for the chance of the upper level. -/
theorem atom_half (ω : (Two →L[ℂ] Two) →ₗ[ℂ] ℂ) (one : ω 1 = 1) {a y : ℝ} (small : ∀ B, ‖ω (flip a * B - B * flip a)‖ ≤ y * ‖B‖) (y0 : 0 ≤ y) : 2 * |a| * |2 * (ω upper).re - 1| ≤ y := by
  have h := (small side).trans (mul_le_of_le_one_right y0 side_small)
  rw [atom_tells ω one] at h
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans h
  have := Complex.abs_re_le_norm (2 * ω upper - 1)
  simpa using this

/-- **Light leaves no part of the atom alone**, if the two levels have different energies and the light acts on the atom at all. -/
theorem atom_whole {q a : ℝ} (q0 : q ≠ 0) (a0 : a ≠ 0) {X : Two →L[ℂ] Two} (h : ((q : ℂ) • upper) * X = X * ((q : ℂ) • upper)) (g : flip a * X = X * flip a) : ∃ c : ℂ, X = c • (1 : Two →L[ℂ] Two) := by
  have q1 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q0
  have a1 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a0
  have u : upper * X = X * upper := by
    rw [num_left, num_right] at h
    have := congrArg (fun Z : Two →L[ℂ] Two => (q : ℂ)⁻¹ • Z) h
    simpa only [smul_smul, inv_mul_cancel₀ q1, one_smul] using this
  have split : ∀ v : Two, v = v true • level true + v false • level false := fun v => same fun b => by
    rw [at_add, at_smul, at_smul, level_at, level_at]
    cases b <;> simp
  have ut : upper (level true) = level true := same fun b => by rw [upper_at, level_at, level_at]; cases b <;> simp
  have uf : upper (level false) = 0 := same fun b => by
    rw [upper_at, level_at, none_at]
    cases b <;> simp
  have ft : flip a (level true) = (a : ℂ) • level false := same fun b => by rw [flip_at, at_smul, level_at, level_at]; cases b <;> simp
  have tf : X (level true) false = 0 := by
    have := congrArg (fun Z : Two →L[ℂ] Two => Z (level true) false) u
    simp only [ContinuousLinearMap.mul_apply, ut, upper_at] at this
    simpa using this.symm
  have ff : (a : ℂ) • X (level false) = flip a (X (level true)) := by
    have := congrArg (fun Z : Two →L[ℂ] Two => Z (level true)) g
    simp only [ContinuousLinearMap.mul_apply, ft, map_smul] at this
    exact this.symm
  have fb : ∀ b, X (level false) b = X (level true) (!b) := fun b => by
    have := congrArg (fun v : Two => v b) ff
    simp only [at_smul, flip_at, smul_eq_mul] at this
    exact mul_left_cancel₀ a1 this
  refine ⟨X (level true) true, ContinuousLinearMap.ext fun v => same fun b => ?_⟩
  conv_lhs => rw [split v, map_add, map_smul, map_smul]
  rw [at_add, at_smul, at_smul, ContinuousLinearMap.smul_apply, at_smul, ContinuousLinearMap.one_apply, fb]
  cases b <;> simp [tf, mul_comm]

/-- The same in the words of `Evenmix`. -/
theorem atom_Whole {q a : ℝ} (q0 : q ≠ 0) (a0 : a ≠ 0) : Whole ![(q : ℂ) • upper, flip a] := fun _ com => atom_whole q0 a0 (com 0).1 (com 1).1

theorem upper_not_number (c : ℂ) : upper ≠ c • (1 : Two →L[ℂ] Two) := fun e => by
  have t := congrArg (fun Z : Two →L[ℂ] Two => Z (level true) true) e
  have f := congrArg (fun Z : Two →L[ℂ] Two => Z (level false) false) e
  simp [upper_at, level_at, ContinuousLinearMap.smul_apply, at_smul] at t f
  exact one_ne_zero (t.trans f.symm)

theorem flip_not_number (c : ℂ) : Inquanta.flip 1 ≠ c • (1 : Two →L[ℂ] Two) := fun e => by
  have t := congrArg (fun Z : Two →L[ℂ] Two => Z (level true) true) e
  have f := congrArg (fun Z : Two →L[ℂ] Two => Z (level true) false) e
  simp [flip_at, level_at, ContinuousLinearMap.smul_apply, at_smul] at t f

/-- Without light the level of the atom is left alone. -/
theorem dark_not_whole (q : ℝ) : ¬ Whole ![(q : ℂ) • upper, flip 0] := fun w => by
  have z : flip 0 = 0 := ContinuousLinearMap.ext fun v => same fun b => by
    rw [flip_at, Complex.ofReal_zero, zero_mul, ContinuousLinearMap.zero_apply, none_at]
  obtain ⟨c, hc⟩ := w upper fun i => by
    fin_cases i
    · refine ⟨?_, ?_⟩
      · show ((q : ℂ) • upper) * upper = upper * ((q : ℂ) • upper)
        rw [num_left, num_right]
      · show adjoint ((q : ℂ) • upper) * upper = upper * adjoint ((q : ℂ) • upper)
        rw [map_smulₛₗ, upper_sym, num_left, num_right]
    · refine ⟨?_, ?_⟩
      · show flip 0 * upper = upper * flip 0
        rw [z, zero_mul, mul_zero]
      · show adjoint (flip 0) * upper = upper * adjoint (flip 0)
        rw [flip_sym, z, zero_mul, mul_zero]
  exact upper_not_number c hc

/-- If both levels have the same energy, then the light leaves `flip` alone. -/
theorem level_not_whole (a : ℝ) : ¬ Whole ![((0 : ℝ) : ℂ) • upper, flip a] := fun w => by
  have z : flip a = (a : ℂ) • Inquanta.flip 1 := ContinuousLinearMap.ext fun v => same fun b => by
    rw [flip_at, ContinuousLinearMap.smul_apply, at_smul, flip_at, Complex.ofReal_one, one_mul, smul_eq_mul]
  obtain ⟨c, hc⟩ := w (Inquanta.flip 1) fun i => by
    fin_cases i
    · simp
    · constructor
      · show flip a * Inquanta.flip 1 = Inquanta.flip 1 * flip a
        rw [z, num_left, num_right]
      · show adjoint (flip a) * Inquanta.flip 1 = Inquanta.flip 1 * adjoint (flip a)
        rw [flip_sym, z, num_left, num_right]
  exact flip_not_number c hc

/-- The atom has finitely many levels. -/
theorem two_fin : FiniteDimensional ℂ Two := FiniteDimensional.of_injective ({ toFun := fun v => fun b => v b, map_add' := fun v w => funext fun b => at_add v w b, map_smul' := fun c v => funext fun b => at_smul c v b } : Two →ₗ[ℂ] Bool → ℂ) fun _ _ e => same fun b => congrFun e b

theorem energy_sym (q : ℝ) : IsSelfAdjoint ((q : ℂ) • upper) := (show IsSelfAdjoint (q : ℂ) from Complex.conj_ofReal q).smul (show IsSelfAdjoint upper from upper_sym)

theorem energy_not_number {q : ℝ} (q0 : q ≠ 0) (c : ℂ) : (q : ℂ) • upper ≠ c • (1 : Two →L[ℂ] Two) := fun e => by
  have := congrArg (fun Z : Two →L[ℂ] Two => (q : ℂ)⁻¹ • Z) e
  simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr q0), one_smul] at this
  exact upper_not_number _ this

/-- **The atom in thermal equilibrium has to move in light.** -/
theorem warm_atom {q a β : ℝ} (q0 : q ≠ 0) (a0 : a ≠ 0) (β0 : β ≠ 0) : ∃ B, warm β ((q : ℂ) • upper) (flip a * B - B * flip a) ≠ 0 := by
  have := two_fin
  have w : Whole fun o : Option Unit => o.elim ((q : ℂ) • upper) fun _ => flip a := fun X com => atom_whole q0 a0 (com none).1 (com (some ())).1
  obtain ⟨_, B, hB⟩ := warm_moves (energy_sym q) β0 (energy_not_number q0) w
  exact ⟨B, hB⟩

end atom

#print axioms two_sub
#print axioms none_at
#print axioms num_left
#print axioms num_right
#print axioms level_at
#print axioms side_at
#print axioms side_sym
#print axioms side_small
#print axioms flip_side
#print axioms atom_tells
#print axioms atom_half
#print axioms atom_whole
#print axioms atom_Whole
#print axioms upper_not_number
#print axioms flip_not_number
#print axioms dark_not_whole
#print axioms level_not_whole
#print axioms two_fin
#print axioms energy_sym
#print axioms energy_not_number
#print axioms warm_atom
end Evenatom
