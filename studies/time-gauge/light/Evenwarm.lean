import Evenmix
import Mathlib.Analysis.InnerProductSpace.Spectrum

/- **Warm matter has to move in strong light.** Matter in thermal equilibrium at a finite temperature does not have the same chance for all its levels, unless they all have the same energy (`heat_flat`). Then `Evenmix` says that it is not at rest when light acts on it that leaves no part of it alone (`warm_moves`). -/
namespace Evenwarm
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)
open Evenmix

section warm
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- The thermal weight `exp (-β h)`, not yet divided by its sum. -/
noncomputable def heat (β : ℝ) (h : Q →L[ℂ] Q) : Q →L[ℂ] Q := NormedSpace.exp ℝ ((-β) • h)

/-- The mean of `X` in thermal equilibrium. -/
noncomputable def warm (β : ℝ) (h X : Q →L[ℂ] Q) : ℂ := tr (heat β h * X) / tr (heat β h)

omit [CompleteSpace Q] in
/-- It is the same exponential if the numbers are taken as complex numbers. -/
theorem heat_eq (β : ℝ) (h : Q →L[ℂ] Q) : heat β h = NormedSpace.exp ℂ ((-(β : ℂ)) • h) := by
  rw [heat, NormedSpace.exp_eq_exp ℝ ℂ, ← Complex.ofReal_neg, Complex.coe_smul]

theorem heat_sym {h : Q →L[ℂ] Q} (self : IsSelfAdjoint h) (β : ℝ) : IsSelfAdjoint (heat β h) := by
  have : IsSelfAdjoint ((-β) • h) := (IsSelfAdjoint.all (-β)).smul self
  rw [IsSelfAdjoint, heat, NormedSpace.star_exp, this.star_eq]

theorem heat_halves (β : ℝ) (h : Q →L[ℂ] Q) : heat β h = heat (β / 2) h * heat (β / 2) h := by
  rw [heat, heat, ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
  congr 2
  ring

omit [CompleteSpace Q] in
theorem heat_com (β : ℝ) (h : Q →L[ℂ] Q) : h * heat β h = heat β h * h := (((Commute.refl h).smul_right (-β)).exp_right ℝ).eq

/-- A level with the energy `r` has the thermal weight `exp (-β r)`. -/
theorem heat_level {h : Q →L[ℂ] Q} {v : Q} {r : ℝ} (e : h v = (r : ℂ) • v) (β : ℝ) : heat β h v = (Real.exp (-β * r) : ℂ) • v := by
  have p : ∀ n : ℕ, (((-β) • h) ^ n) v = (((-β * r) ^ n : ℝ) : ℂ) • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, ContinuousLinearMap.smul_apply, e, ← Complex.coe_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have l := ((ContinuousLinearMap.apply ℂ Q v : (Q →L[ℂ] Q) →L[ℂ] Q)).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-β) • h))
  have m := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-β * r)).smul_const v
  rw [← Real.exp_eq_exp_ℝ] at m
  refine (l.unique (m.congr_fun fun n => ?_)).trans (Complex.coe_smul _ v).symm
  show ((n.factorial : ℝ)⁻¹ • ((-β) • h) ^ n) v = ((n.factorial : ℝ)⁻¹ • (-β * r) ^ n) • v
  rw [ContinuousLinearMap.smul_apply, p, smul_assoc, Complex.coe_smul]

variable [FiniteDimensional ℂ Q]

/-- If all levels have the same thermal weight at a finite temperature, then they have the same energy. -/
theorem heat_flat [Nontrivial Q] {h : Q →L[ℂ] Q} (self : IsSelfAdjoint h) {β : ℝ} {z : ℂ} (β0 : β ≠ 0) (e : heat β h = z • (1 : Q →L[ℂ] Q)) : ∃ c : ℂ, h = c • (1 : Q →L[ℂ] Q) := by
  have sym : (h : Q →ₗ[ℂ] Q).IsSymmetric := self.isSymmetric
  let b := sym.eigenvectorBasis rfl
  let r := sym.eigenvalues rfl
  have lev : ∀ j, h (b j) = (r j : ℂ) • b j := sym.apply_eigenvectorBasis rfl
  have w : ∀ j, (Real.exp (-β * r j) : ℂ) = z := fun j => by
    have k := heat_level (lev j) β
    rw [e, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at k
    exact (smul_left_injective ℂ (b.toBasis.ne_zero j |> fun n => by simpa using n) k).symm
  let j₀ : Fin (Module.finrank ℂ Q) := ⟨0, Module.finrank_pos⟩
  have eq : ∀ j, r j = r j₀ := fun j => mul_left_cancel₀ (neg_ne_zero.mpr β0) (Real.exp_injective (Complex.ofReal_injective ((w j).trans (w j₀).symm)))
  refine ⟨r j₀, ContinuousLinearMap.ext fun v => ?_⟩
  rw [← b.sum_repr v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, lev, eq, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]

theorem tr_star (X : Q →L[ℂ] Q) : tr (adjoint X) = conj (tr X) := by
  rw [tr_sum, tr_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [adjoint_inner_right, inner_conj_symm]

/-- The sum of all thermal weights is not zero. -/
theorem heat_sum [Nontrivial Q] {h : Q →L[ℂ] Q} (self : IsSelfAdjoint h) (β : ℝ) : tr (heat β h) ≠ 0 := fun z => by
  have s : tr (heat β h) = ((∑ j, ‖heat (β / 2) h (stdOrthonormalBasis ℂ Q j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [heat_halves, tr_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.mul_apply, ← adjoint_inner_left, (heat_sym self (β / 2)).adjoint_eq, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [s, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at z
  have zero : heat (β / 2) h = 0 := by
    rw [all_steps (heat (β / 2) h)]
    refine Finset.sum_eq_zero fun j hj => ContinuousLinearMap.ext fun v => ?_
    rw [step_at, norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (z j hj)), smul_zero, ContinuousLinearMap.zero_apply]
  exact not_isUnit_zero (zero ▸ NormedSpace.isUnit_exp ℝ ((-(β / 2)) • h) : IsUnit (0 : Q →L[ℂ] Q))

/-- **Warm matter has to move in strong light.** Matter in thermal equilibrium, whose levels do not all have the same energy, at a finite temperature (`β ≠ 0`). The energy `h` and what the waves do, `g i`, leave no part of it alone. Then some change by the light has a mean that is not zero. -/
theorem warm_moves {ι : Type*} {h : Q →L[ℂ] Q} (self : IsSelfAdjoint h) {β : ℝ} (β0 : β ≠ 0) (levels : ∀ c : ℂ, h ≠ c • (1 : Q →L[ℂ] Q)) {g : ι → Q →L[ℂ] Q} (whole : Whole fun o : Option ι => o.elim h g) : ∃ i B, warm β h (g i * B - B * g i) ≠ 0 := by
  have nt : Nontrivial Q := by
    by_contra no
    rw [not_nontrivial_iff_subsingleton] at no
    exact levels 0 (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
  by_contra no
  push_neg at no
  have Z0 := heat_sum self β
  have d1 : (Module.finrank ℂ Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have G : ∀ i B, tr (heat β h * (g i * B - B * g i)) = 0 := fun i B => (div_eq_zero_iff.mp (no i B)).resolve_right Z0
  have G' : ∀ i B, tr (heat β h * (adjoint (g i) * B - B * adjoint (g i))) = 0 := fun i B => by
    have k := congrArg conj (G i (adjoint B))
    rw [map_zero, ← tr_star, ← star_eq_adjoint, star_mul, star_sub, star_mul, star_mul, (heat_sym self β).star_eq, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, tr_swap] at k
    rw [← neg_sub, mul_neg, ← neg_one_smul ℂ, tr_smul, k, mul_zero]
  have H : ∀ B, tr (heat β h * (h * B - B * h)) = 0 := fun B => by
    rw [mul_sub, tr_sub, ← mul_assoc, ← mul_assoc, tr_swap (heat β h * B) h, ← mul_assoc, heat_com, sub_self]
  let ω : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ := { toFun := fun X => tr (heat β h * X), map_add' := fun X Y => by rw [mul_add, tr_add], map_smul' := fun c X => by rw [mul_smul_comm, tr_smul]; rfl }
  have ev := even whole ω (fun o B => by cases o with | none => exact H B | some i => exact G i B) (fun o B => by
    cases o with
    | none => rw [show Option.elim none h g = h from rfl, self.adjoint_eq]; exact H B
    | some i => exact G' i B)
  have flat : heat β h = (tr (heat β h) / Module.finrank ℂ Q) • (1 : Q →L[ℂ] Q) := ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => by
    have k := ev (step u v)
    have s : heat β h * step u v = step u (heat β h v) := ContinuousLinearMap.ext fun x => by rw [ContinuousLinearMap.mul_apply, step_at, step_at, map_smul]
    rw [show ω (step u v) = tr (heat β h * step u v) from rfl, show ω 1 = tr (heat β h) from congrArg tr (mul_one _), s, tr_step, tr_step] at k
    rw [k, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right]
    ring
  obtain ⟨c, hc⟩ := heat_flat self β0 flat
  exact levels c hc

end warm

#print axioms heat_eq
#print axioms heat_sym
#print axioms heat_halves
#print axioms heat_com
#print axioms heat_level
#print axioms heat_flat
#print axioms tr_star
#print axioms heat_sum
#print axioms warm_moves
end Evenwarm
