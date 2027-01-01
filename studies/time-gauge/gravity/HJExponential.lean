import HJCommutator

/-! # Formal solution from a quadratic Hamilton–Jacobi equation

All statements hold coefficientwise. The operator identity on the
exponential is proved before imposing the phase equation. Symmetry
of the quadratic term after applying the multiplier follows from
commutation and the double commutator.
-/
noncomputable section
namespace ADM.HJExp
open Finset
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℂ W]
variable [Module ℝ W] [IsScalarTower ℝ ℂ W]
variable (mul : V →ₗ[ℝ] Module.End ℂ W) (seed : W) (s : ℕ → V) (K : Module.End ℂ W)
  (γ : V →ₗ[ℝ] V →ₗ[ℝ] V) (volume U : V) (c : ℝ)

private theorem commute_twice {A : Type} [Ring A] (T X Y : A) (h : X*Y = Y*X) :
    (T*X-X*T)*Y-Y*(T*X-X*T) = (T*Y-Y*T)*X-X*(T*Y-Y*T) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  rw [h, ← mul_assoc Y X T, ← mul_assoc X Y T, h]
  abel

theorem effective_symm
    (hcomm : ∀ a b, mul a * mul b = mul b * mul a)
    (hsecond : ∀ a b, br (br K (mul a)) (mul b) = (-2:ℂ) • mul (γ a b))
    (a b : V) : mul (γ a b) = mul (γ b a) := by
  have e : br (br K (mul a)) (mul b) = br (br K (mul b)) (mul a) :=
    commute_twice _ _ _ (hcomm a b)
  rw [hsecond, hsecond] at e
  exact smul_right_injective (Module.End ℂ W) (by norm_num : (-2:ℂ) ≠ 0) e

omit [Module ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem weighted (f : ℕ → ℕ → Module.End ℂ W) (hs : ∀ i j, f i j = f j i) (n : ℕ) :
    ∑ i ∈ antidiagonal n, (2*((i.1:ℂ)+1)) • f i.1 i.2 =
      ((n:ℂ)+2) • ∑ i ∈ antidiagonal n, f i.1 i.2 := by
  have twice (z : ℂ) (v : Module.End ℂ W) : (2*z) • v = z • v + z • v := by
    rw [two_mul, add_smul]
  simp only [twice, sum_add_distrib]
  conv_lhs =>
    rhs
    rw [DustSeries.swap_sum n (fun i j => ((i:ℂ)+1) • f i j)]
  rw [← sum_add_distrib, Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [hs i.2 i.1, ← add_smul, ← mem_antidiagonal.mp hi, Nat.cast_add]
  congr 1
  ring

private def force (n : ℕ) : Module.End ℂ W :=
  ∑ i ∈ antidiagonal n, (Complex.I * ((i.1:ℂ)+1)) • response mul s γ volume c (s i.1) i.2

private theorem force_eq
    (hcomm : ∀ a b, mul a * mul b = mul b * mul a)
    (hfirst : ∀ a, br K (mul a) seed = (-2 * Complex.I * (c:ℂ)) • mul (γ volume a) seed)
    (hsecond : ∀ a b, br (br K (mul a)) (mul b) = (-2:ℂ) • mul (γ a b))
    (n : ℕ) : act (fun i => br K (drive mul s i)) (wave mul seed s) n =
      act (force mul s γ volume c) (wave mul seed s) n := by
  simp only [act, drive, br_scale, LinearMap.smul_apply,
    response_eq mul seed s K γ volume c hcomm hfirst hsecond, Finset.smul_sum,
    force, LinearMap.sum_apply]
  exact DustSeries.triple n (fun i j k =>
    (Complex.I * ((i:ℂ)+1)) • response mul s γ volume c (s i) j (wave mul seed s k))

/-- Coefficients of 2 c γ(volume, σ) + γ(σ, σ). -/
def energy : ℕ → V
  | 0 => 0
  | 1 => (2*c) • γ volume (s 0)
  | n+2 => (2*c) • γ volume (s (n+1)) + ∑ i ∈ antidiagonal n, γ (s i.1) (s i.2)

private theorem phase_scalar (x : ℂ) :
    Complex.I*x*(-2*Complex.I*(c:ℂ)) = x*(2*(c:ℂ)) := by
  rw [show Complex.I*x*(-2*Complex.I*(c:ℂ)) =
    -2*x*(c:ℂ)*(Complex.I*Complex.I) by ring, Complex.I_mul_I]
  ring

private theorem mixed_scalar (x : ℂ) : Complex.I*x*(-2*Complex.I) = 2*x := by
  rw [show Complex.I*x*(-2*Complex.I) = -2*x*(Complex.I*Complex.I) by ring, Complex.I_mul_I]
  ring

private theorem force_deriv
    (hs : ∀ a b, mul (γ a b) = mul (γ b a)) :
    force mul s γ volume c = deriv (mul ∘ energy s γ volume c) := by
  have cast (r : ℝ) (A : Module.End ℂ W) : r • A = (r:ℂ) • A := by
    rw [show (r:ℂ) = r • (1:ℂ) by rw [Complex.real_smul, mul_one], smul_one_smul]
  funext n
  cases n with
  | zero =>
    simp only [force, Nat.antidiagonal_zero, sum_singleton, response, deriv, Function.comp_apply,
      energy, map_smul, cast, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_smul, phase_scalar]
  | succ n =>
    rw [force, Finset.Nat.sum_antidiagonal_succ']
    simp only [response, smul_smul, phase_scalar, mixed_scalar, deriv, Function.comp_apply,
      energy, map_add, map_sum, map_smul, cast, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Nat.cast_add, Nat.cast_one, smul_add]
    rw [weighted (fun i j => mul (γ (s i) (s j))) (fun i j => hs _ _) n,
      show (n:ℂ)+1+1 = (n:ℂ)+2 by ring]

/-- Full action on the exponential before imposing the phase equations. -/
theorem hamiltonian
    (hcomm : ∀ a b, mul a * mul b = mul b * mul a)
    (hk : K seed = 0)
    (hfirst : ∀ a, br K (mul a) seed = (-2 * Complex.I * (c:ℂ)) • mul (γ volume a) seed)
    (hsecond : ∀ a b, br (br K (mul a)) (mul b) = (-2:ℂ) • mul (γ a b))
    (n : ℕ) : K (wave mul seed s n) =
      act (mul ∘ energy s γ volume c) (wave mul seed s) n := by
  apply transfer (drive mul s) _ (wave mul seed s) (evolve_deriv _ _) K _ _ _ n
  · rw [wave_zero, hk, Function.comp_apply, energy, map_zero]
    rfl
  · intro i j
    rw [Function.comp_apply, drive, mul_smul_comm, smul_mul_assoc, hcomm]
  · intro m
    rw [force_eq mul seed s K γ volume c hcomm hfirst hsecond,
      force_deriv mul s γ volume c (effective_symm mul K γ hcomm hsecond)]

/-- The formal wave satisfies (K + ε M(U))p = 0 at every positive order.
The order-zero equation is K seed = 0. -/
theorem solve
    (hcomm : ∀ a b, mul a * mul b = mul b * mul a)
    (hk : K seed = 0)
    (hfirst : ∀ a, br K (mul a) seed = (-2 * Complex.I * (c:ℂ)) • mul (γ volume a) seed)
    (hsecond : ∀ a b, br (br K (mul a)) (mul b) = (-2:ℂ) • mul (γ a b))
    (hzero : U + (2*c) • γ volume (s 0) = 0)
    (hnext : ∀ n, (2*c) • γ volume (s (n+1)) +
      ∑ i ∈ antidiagonal n, γ (s i.1) (s i.2) = 0)
    (n : ℕ) : K (wave mul seed s (n+1)) + mul U (wave mul seed s n) = 0 := by
  have first : energy s γ volume c 1 = -U := by
    rw [energy, eq_neg_iff_add_eq_zero, add_comm]
    exact hzero
  have rest : ∀ j, energy s γ volume c (j+2) = 0 := fun j => hnext j
  have e : energy s γ volume c 0 = 0 := rfl
  rw [hamiltonian mul seed s K γ volume c hcomm hk hfirst hsecond,
    act, Finset.Nat.sum_antidiagonal_succ]
  cases n with
  | zero =>
    simp only [Function.comp_apply, e, map_zero, LinearMap.zero_apply, Nat.antidiagonal_zero,
      sum_singleton, first, map_neg, LinearMap.neg_apply, zero_add, neg_add_cancel]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Function.comp_apply, e, first, rest, map_zero, LinearMap.zero_apply, map_neg,
      LinearMap.neg_apply, sum_const_zero, add_zero, zero_add, neg_add_cancel]

#print axioms effective_symm
#print axioms hamiltonian
#print axioms solve
end ADM.HJExp
