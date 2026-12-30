import HalfMomentsOdd

/-!
# Explicit polynomial section and all invariant complex linear functionals

Every invariant functional is determined by the even moments of the
single variable field 1. After division by the Gaussian pairing numbers
the data are exactly the values of a linear functional on powers of
the formal variance. Any sequence of complex numbers is allowed.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open TorusSpace Polynomial Variance
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1100000

/-- The number of pairings of 2n labels, as a complex scalar. -/
def pairings : ℕ → ℂ
  | 0 => 1
  | n+1 => ((↑(2*n : ℕ) : ℂ)+1) * pairings n

theorem pairings_ne (n : ℕ) : pairings n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [pairings]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (2*n)) ih

private theorem poly_two (m : ℕ) :
    poly (field 1 ^ (m+2)) = ((m:ℂ)+1) • (X * poly (field 1 ^ m)) := by
  rw [pow_succ' _ (m+1),poly_step,power _ (d_mul 1),d_field,unit_B,lit_one,one_mul,
    map_smul,mul_smul_comm]

theorem poly_even (n : ℕ) :
    poly (field 1 ^ (2*n)) = pairings n • (X^n : ℂ[X]) := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero,poly_one,pairings,pow_zero,one_smul]
  | succ n ih =>
    rw [Nat.mul_succ,poly_two,ih,mul_smul_comm,smul_smul,pairings,pow_succ']

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Extend values on the monomials linearly. -/
def sequence (a : ℕ → W) : ℂ[X] →ₗ[ℂ] W where
  toFun q := q.sum fun n c => c • a n
  map_add' p q := sum_add_index p q _ (by intro n; exact zero_smul _ _) (by
    intro n b c
    exact add_smul b c (a n))
  map_smul' c p := by
    rw [sum_smul_index p c (fun n r => r • a n) (fun n => zero_smul _ (a n)),RingHom.id_apply,Polynomial.smul_sum]
    simp only [mul_smul]

theorem sequence_power (a : ℕ → W) (n : ℕ) : sequence a (X^n) = a n := by
  change (X^n : ℂ[X]).sum (fun k c => c • a k) = _
  rw [← monomial_one_right_eq_X_pow,sum_monomial_index (n:=n) (1:ℂ) (fun k c => c • a k) (zero_smul _ (a n)),one_smul]

theorem monomial_ext {f g : ℂ[X] →ₗ[ℂ] W} (h : ∀ n : ℕ, f (X^n) = g (X^n)) : f = g := by
  apply LinearMap.ext
  intro p
  conv_lhs => rw [← sum_C_mul_X_pow_eq p]
  conv_rhs => rw [← sum_C_mul_X_pow_eq p]
  simp only [sum_def,map_sum,← smul_eq_C_mul,map_smul,h]

/-- This is a linear section. Multiplicativity and invariance of
its representatives are not assumed. -/
def unitLift : ℂ[X] →ₗ[ℂ] P := sequence fun n => (pairings n)⁻¹ • field 1 ^ (2*n)

theorem unitLift_power (n : ℕ) : unitLift (X^n) = (pairings n)⁻¹ • field 1 ^ (2*n) :=
  sequence_power _ n

theorem poly_section : poly.comp unitLift = LinearMap.id := by
  apply monomial_ext
  intro n
  rw [LinearMap.comp_apply,unitLift_power,map_smul,poly_even,
    inv_smul_smul₀ (pairings_ne n),LinearMap.id_apply]

theorem poly_unitLift (q : ℂ[X]) : poly (unitLift q) = q :=
  LinearMap.congr_fun poly_section q

theorem pullback (r : ℂ[X] →ₗ[ℂ] ℂ) : Invariant (r.comp poly) := by
  intro X p
  rw [LinearMap.comp_apply,poly_D,map_zero]

variable {ℓ : P →ₗ[ℂ] ℂ}

theorem Invariant.reconstruct (H : Invariant ℓ) : (ℓ.comp unitLift).comp poly = ℓ := by
  have G := pullback (ℓ.comp unitLift)
  apply G.ext H
  intro n
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [hm,← two_mul,LinearMap.comp_apply,poly_even,map_smul,LinearMap.comp_apply,
      unitLift_power,map_smul,smul_inv_smul₀ (pairings_ne m)]
  · rw [hm,G.odd,H.odd]

theorem Invariant.even (H : Invariant ℓ) (n : ℕ) :
    ℓ (field 1 ^ (2*n)) = pairings n * (ℓ.comp unitLift) (X^n) := by
  have h := LinearMap.congr_fun H.reconstruct (field 1 ^ (2*n))
  rw [LinearMap.comp_apply,poly_even,map_smul,smul_eq_mul] at h
  exact h.symm

theorem factor (ℓ : P →ₗ[ℂ] ℂ) (H : Invariant ℓ) :
    ∃! r : ℂ[X] →ₗ[ℂ] ℂ, r.comp poly = ℓ := by
  refine ⟨ℓ.comp unitLift,H.reconstruct,?_⟩
  intro r hr
  rw [← hr,LinearMap.comp_assoc,poly_section,LinearMap.comp_id]

theorem invariant_iff (ℓ : P →ₗ[ℂ] ℂ) :
    Invariant ℓ ↔ ∃! r : ℂ[X] →ₗ[ℂ] ℂ, r.comp poly = ℓ := by
  refine ⟨factor ℓ,?_⟩
  rintro ⟨r,rfl,_⟩
  exact pullback r

theorem arbitrary_even (a : ℕ → ℂ) :
    ∃! ℓ : P →ₗ[ℂ] ℂ, Invariant ℓ ∧ ∀ n, ℓ (field 1 ^ (2*n)) = a n := by
  let r := sequence fun n => (pairings n)⁻¹ * a n
  have h (n : ℕ) : (r.comp poly) (field 1 ^ (2*n)) = a n := by
    rw [LinearMap.comp_apply,poly_even,map_smul,show r (X^n) = _ from
      sequence_power (fun n => (pairings n)⁻¹ * a n) n,smul_eq_mul,mul_inv_cancel_left₀ (pairings_ne n)]
  refine ⟨r.comp poly,⟨pullback r,h⟩,?_⟩
  rintro m ⟨hm,he⟩
  apply hm.ext (pullback r)
  intro n
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [hk,← two_mul,he,h]
  · rw [hk,hm.odd,(pullback r).odd]

#print axioms poly_even
#print axioms poly_section
#print axioms Invariant.reconstruct
#print axioms factor
#print axioms invariant_iff
#print axioms arbitrary_even
end ADM.Quantum.HalfFock.Moments
