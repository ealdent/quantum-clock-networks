import ModularTime.Shared

/-! A conditional sharp lower bound for the same two spectra. The
sole transcendence input is left explicit. -/
namespace ModularTime.Eight
open Real Finset Returns
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J]

open Polynomial

def base := phase (π/√2)
def signed (a b : J → ℤ) (z : ℂ) := ∑ i, (-1:ℂ)^a i * z^b i

theorem sign (n : ℤ) : (-1:ℂ)^n = 1 ∨ (-1:ℂ)^n = -1 :=
  (Int.even_or_odd n).imp Even.neg_one_zpow Odd.neg_one_zpow

theorem vanish (trans : Transcendental ℤ base) (a b : J → ℤ)
    (h : signed a b base = 0) {z : ℂ} (nz : z ≠ 0) : signed a b z = 0 := by
  classical
  obtain ⟨n,bound⟩ := (Set.finite_range b).bddBelow
  let f (j : J) : ℤ := if (-1:ℂ)^a j = 1 then 1 else -1
  have fg (j : J) : (f j:ℂ) = (-1:ℂ)^a j := by
    rcases sign (a j) with s|s <;> norm_num [f,s]
  let P : ℤ[X] := ∑ i, C (f i) * X^(b i-n).toNat
  have k (y : ℂ) (ne : y ≠ 0) : aeval y P = signed a b y/y^n := by
    unfold P signed
    rw [map_sum,div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have b' := bound (Set.mem_range_self i)
    rw [map_mul,map_pow,aeval_C,aeval_X,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr b'),
      zpow_sub₀ ne]
    simp [fg,div_eq_mul_inv,mul_assoc]
  have p : P = 0 := (transcendental_iff.mp trans) P (by
    rw [k base (Complex.exp_ne_zero _),h,zero_div])
  have g := k z nz
  rw [p,map_zero] at g
  exact (div_eq_zero_iff.mp g.symm).resolve_right (zpow_ne_zero _ nz)

theorem times (p : ℤ) (a : ℝ) : phase (p*a) = phase a ^ p := by
  unfold phase
  push_cast
  rw [mul_assoc,Complex.exp_int_mul]

theorem wave (p q : ℤ) : phase (u p q) = (-1:ℂ)^p * base^q := by
  rw [show u p q = p*π+q*(π/√2) by unfold u;ring,phase_add,times,times,
    show phase π = -1 from Complex.exp_pi_mul_I]
  rfl

theorem wave' (p q : ℤ) : phase (√2 * u p q) = (-1:ℂ)^q * base^(2*p) := by
  rw [show √2*u p q = u q (2*p) by unfold u;push_cast;field_simp;ring_nf;rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)];ring,wave]

theorem wave'' (p q : ℤ) : phase ((√2-1)*u p q) =
    (-1:ℂ)^(q-p) * base^(2*p-q) := by
  rw [show (√2-1)*u p q = u (q-p) (2*p-q) by
    unfold u;push_cast;field_simp;ring_nf;rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)];ring,wave]

end
end ModularTime.Eight
