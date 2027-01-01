import HJFormal

/-! # Exponentiating a phase and commuting a second-order operator

The coefficient sequence p is characterized by p' = i M(σ') p and
p(0) = seed. The phase starts in degree one. The first commutator
on seed and the full second commutator suffice to compute the first
commutator on every coefficient.
-/
noncomputable section
namespace ADM.HJExp
open Finset
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem br_scale (D A : Module.End ℂ W) (z : ℂ) :
    br D (z • A) = z • br D A := by
  rw [br, br, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem scaled_comm {A B : Module.End ℂ W} (h : A * B = B * A) (x y : ℂ) :
    (x • A) * (y • B) = (y • B) * (x • A) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, h, smul_comm]

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable [Module ℝ W] [IsScalarTower ℝ ℂ W]
variable (mul : V →ₗ[ℝ] Module.End ℂ W) (seed : W) (s : ℕ → V) (K : Module.End ℂ W)
  (γ : V →ₗ[ℝ] V →ₗ[ℝ] V) (volume U : V) (c : ℝ)

def drive (j : ℕ) := (Complex.I * ((j:ℂ)+1)) • mul (s j)

def wave : ℕ → W := evolve (drive mul s) seed

theorem wave_zero : wave mul seed s 0 = seed := evolve_zero _ _

theorem wave_step (n : ℕ) : ((n:ℂ)+1) • wave mul seed s (n+1) =
    Complex.I • ∑ i ∈ antidiagonal n, ((i.1:ℂ)+1) • mul (s i.1) (wave mul seed s i.2) := by
  have e := congrFun (evolve_deriv (drive mul s) seed) n
  simpa only [wave, deriv, act, drive, LinearMap.smul_apply, Finset.smul_sum, smul_smul] using e

theorem spatial (D : Module.End ℂ W) (h0 : D seed = 0)
    (hD : ∀ j, D * mul (s j) = mul (s j) * D) (n : ℕ) : D (wave mul seed s n) = 0 := by
  have e : ∀ j, br D (drive mul s j) = 0 := by
    intro j
    rw [drive, br_scale, br, hD, sub_self, smul_zero]
  have r := transfer (drive mul s) (fun _ => 0) (wave mul seed s) (evolve_deriv _ _)
    D (by rw [wave_zero, h0]; rfl) (by intros; rw [zero_mul, mul_zero])
    (by intro k; simp only [act, e, deriv, smul_zero]) n
  simpa only [act, LinearMap.zero_apply, sum_const_zero] using r

/-- Effective multiplier for [K,M(a)] on the exponential. -/
def response (a : V) : ℕ → Module.End ℂ W
  | 0 => (-2 * Complex.I * (c:ℂ)) • mul (γ volume a)
  | j+1 => (-2 * Complex.I) • mul (γ a (s j))

theorem response_eq
    (hcomm : ∀ a b, mul a * mul b = mul b * mul a)
    (hfirst : ∀ a, br K (mul a) seed = (-2 * Complex.I * (c:ℂ)) • mul (γ volume a) seed)
    (hsecond : ∀ a b, br (br K (mul a)) (mul b) = (-2:ℂ) • mul (γ a b))
    (a : V) : ∀ n, br K (mul a) (wave mul seed s n) =
      act (response mul s γ volume c a) (wave mul seed s) n := by
  apply transfer (drive mul s) _ _ (evolve_deriv _ _) _
  · rw [evolve_zero, response, LinearMap.smul_apply]
    exact hfirst a
  · intro i j
    cases i <;> exact scaled_comm (hcomm _ _) _ _
  · intro n
    apply sum_congr rfl
    intro i _
    have e : br (br K (mul a)) (drive mul s i.1) = deriv (response mul s γ volume c a) i.1 := by
      rw [drive, br_scale, hsecond, deriv, response, smul_smul, smul_smul]
      congr 1
      ring
    exact LinearMap.congr_fun e _

theorem commutator
    (hcomm : ∀ a b, mul a * mul b = mul b * mul a)
    (hfirst : ∀ a, br K (mul a) seed = (-2 * Complex.I * (c:ℂ)) • mul (γ volume a) seed)
    (hsecond : ∀ a b, br (br K (mul a)) (mul b) = (-2:ℂ) • mul (γ a b))
    (a : V) (n : ℕ) : br K (mul a) (wave mul seed s (n+1)) =
      (-2 * Complex.I * (c:ℂ)) • mul (γ volume a) (wave mul seed s (n+1)) +
      (-2 * Complex.I) • ∑ i ∈ antidiagonal n, mul (γ a (s i.1)) (wave mul seed s i.2) := by
  rw [response_eq mul seed s K γ volume c hcomm hfirst hsecond, act,
    Finset.Nat.sum_antidiagonal_succ]
  simp only [response, LinearMap.smul_apply, Finset.smul_sum]

#print axioms wave_zero
#print axioms wave_step
#print axioms spatial
#print axioms response_eq
#print axioms commutator
end ADM.HJExp
