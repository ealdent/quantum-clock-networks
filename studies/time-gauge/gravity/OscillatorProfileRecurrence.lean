import OscillatorProfileCommutation

/-! # Algebraic exclusion of the constant-mode creation moments -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200
namespace Fixed
open Moments (coord)


theorem rise_wave (a f g : R) (p : P) : rise a (wave f g p) = wave f g (rise a p) := by
  rw [wave_apply,map_add,map_smul,rise_commute a f,rise_commute a g,wave_apply]

theorem wave_commute (f g a b : R) (p : P) : wave f g (wave a b p) = wave a b (wave f g p) := by
  rw [wave_apply f g,rise_wave,rise_wave,←map_smul,←map_add,←wave_apply f g]

theorem pow_swap {U V : Module.End ℂ P} (e : ∀ p, U (V p) = V (U p)) (n : ℕ) (p : P) :
    (U^n) (V p) = V ((U^n) p) := by
  induction n with
  | zero => rw [pow_zero,Module.End.one_apply,Module.End.one_apply]
  | succ n ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,e]

/-- Differentiating a repeated raising operator with commuting commutator. -/
theorem pow_rule {T U V : Module.End ℂ P} {b : ℂ}
    (h : ∀ p, T (U p) = U (T p) + b • V p)
    (e : ∀ p, U (V p) = V (U p)) (n : ℕ) (p : P) :
    T ((U^(n+1)) p) = (U^(n+1)) (T p) + (((n+1:ℕ):ℂ) * b) • V ((U^n) p) := by
  induction n with
  | zero => simpa using h p
  | succ n ih =>
    rw [pow_succ' U (n+1),Module.End.mul_apply,Module.End.mul_apply,h,ih,map_add,map_smul,
      e,← Module.End.mul_apply U (U^n) p,← pow_succ',Nat.cast_succ (n+1)]
    module

theorem twist_nonresonant {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    (((k+1:ℕ):ℂ) * twist a - 1) ≠ 0 := by
  intro h
  have e := congrArg Complex.im h
  have q : (k:ℝ) + 1 ≠ 0 := by positivity
  apply (mul_ne_zero q ha)
  simpa [twist,Complex.mul_im] using e

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {a : ℝ} {J : P →ₗ[ℂ] E}

def Invariant (a : ℝ) (J : P →ₗ[ℂ] E) : Prop := ∀ X p, J (test a X p) = 0

theorem Invariant.mode (h : Invariant a J) (k : ℕ) (p : P) : J (shift a k p) = 0 := by
  rw [shift_apply,map_add,map_smul,h _ _,h _ _,smul_zero,zero_add]

/-- Test the (k+1)-st negative Fourier generator on k+1 copies of the
positive mode and n constant modes. Descending the number of positive
modes starts at the identity with no constant modes. -/
theorem Invariant.diagonal (h : Invariant a J) (ha : a ≠ 0) (n k : ℕ) :
    J (minus k ((plus^k) (((rise 1)^n) 1))) = 0 := by
  have u (j : ℕ) (p : P) := pow_rule (shift_plus a j)
    (wave_commute (cs 0) (sn 0) (C j) (S j)) j p
  have b (j : ℕ) : (((j+1:ℕ):ℂ) * (((j+1:ℕ):ℂ) * twist a - 1)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j) (twist_nonresonant ha j)
  induction n generalizing k with
  | zero =>
    have z := h.mode (k+1) ((plus^(k+1)) 1)
    rw [u,shift_one,map_zero,zero_add,map_smul] at z
    rw [pow_zero,Module.End.one_apply]
    exact (smul_eq_zero.mp z).resolve_left (b k)
  | succ n ih =>
    have z := h.mode (k+1) ((plus^(k+1)) (((rise 1)^(n+1)) 1))
    have q := pow_rule (shift_zero_mode a (k+1)) (rise_wave 1 (C (k+1)) (S (k+1))) n 1
    have e := pow_swap (U := plus) (V := minus (k+1))
      (wave_commute (cs 0) (sn 0) (C (k+1)) (S (k+1))) (k+1)
    rw [u,q,shift_one,map_zero,zero_add,map_smul,e,map_add,map_smul,ih,
      smul_zero,zero_add,map_smul] at z
    exact (smul_eq_zero.mp z).resolve_left (b k)

theorem Invariant.constant_mode (h : Invariant a J) (ha : a ≠ 0) (n : ℕ) :
    J (((rise 1)^(n+1)) 1) = 0 := by
  rw [pow_succ',Module.End.mul_apply]
  simpa only [minus_zero,pow_zero,Module.End.one_apply] using h.diagonal ha n 0

#print axioms pow_rule
#print axioms twist_nonresonant
#print axioms Invariant.diagonal
#print axioms Invariant.constant_mode
end Fixed
end ADM.Quantum.HalfFock.Oscillator.Profile
