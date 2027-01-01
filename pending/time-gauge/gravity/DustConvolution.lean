import ADMFields
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Formal evolution with noncommuting generators

Coefficients are ordinary Taylor coefficients. Each operation below
uses finite sums only, without a topology on the vector space.
-/
noncomputable section
namespace ADM.DustSeries
open Finset
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

theorem swap_sum (n : ℕ) (f : ℕ → ℕ → V) :
    (∑ p ∈ antidiagonal n, f p.1 p.2) = ∑ p ∈ antidiagonal n, f p.2 p.1 := by
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · simp; intros; omega
  · simp; intros; omega
  · simp
  · simp
  · simp

/-- Reassociate a composition without exchanging the two operators. -/
theorem triple (n : ℕ) (f : ℕ → ℕ → ℕ → V) :
    (∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.2, f p.1 r.1 r.2) =
      ∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.1, f r.1 r.2 p.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun ⟨(i,_),(j,k)⟩ _ => ⟨(i+j,k),(i,j)⟩)
    (fun ⟨(_,k),(i,j)⟩ _ => ⟨(i,j+k),(j,k)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by rw [add_assoc, h.2, h.1],trivial⟩
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by rw [← add_assoc, h.2, h.1],trivial⟩
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    dsimp
    rw [h.2]
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    dsimp
    rw [h.2]
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ h
    rfl

def delay (f : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => f n

variable [Module ℝ U] [Module ℝ V] [Module ℝ W]

def deriv (f : ℕ → V) (n : ℕ) : V := ((n : ℝ)+1) • f (n+1)
def degree (f : ℕ → V) (n : ℕ) : V := (n : ℝ) • f n

def act (A : ℕ → U →ₗ[ℝ] V) (p : ℕ → U) (n : ℕ) :=
  ∑ i ∈ antidiagonal n, A i.1 (p i.2)

def prod (A : ℕ → V →ₗ[ℝ] W) (B : ℕ → U →ₗ[ℝ] V) (n : ℕ) : U →ₗ[ℝ] W :=
  ∑ i ∈ antidiagonal n, (A i.1).comp (B i.2)

theorem act_act (A : ℕ → V →ₗ[ℝ] W) (B : ℕ → U →ₗ[ℝ] V) (p : ℕ → U) :
    act A (act B p) = act (prod A B) p := by
  funext n
  simp only [act, prod, map_sum, LinearMap.sum_apply, LinearMap.comp_apply]
  exact triple n (fun i j k => A i (B j (p k)))

theorem act_delay (A : ℕ → U →ₗ[ℝ] V) (p : ℕ → U) :
    act A (delay p) = delay (act A p) := by
  funext n
  cases n with
  | zero => simp [act, delay]
  | succ n =>
    rw [act, Finset.Nat.sum_antidiagonal_succ']
    simp only [delay, map_zero, zero_add, act]


theorem delay_act (A : ℕ → U →ₗ[ℝ] V) (p : ℕ → U) :
    act (delay A) p = delay (act A p) := by
  funext n
  cases n with
  | zero => simp [act, delay]
  | succ n =>
    rw [act, Finset.Nat.sum_antidiagonal_succ]
    simp only [delay, LinearMap.zero_apply, zero_add, act]

theorem deriv_delay (p : ℕ → U) : deriv (delay p) = p + degree p := by
  funext n
  simp only [deriv, delay, degree, Pi.add_apply, add_smul, one_smul, add_comm]

theorem delay_deriv (p : ℕ → U) : delay (deriv p) = degree p := by
  funext n
  cases n <;> simp [deriv, degree, delay]

theorem degree_act (A : ℕ → U →ₗ[ℝ] V) (p : ℕ → U) :
    degree (act A p) = act (degree A) p + act A (degree p) := by
  funext n
  simp only [degree, act, Finset.smul_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : (n:ℝ) = (i.1 : ℝ) + (i.2 : ℝ) := by
    rw [← Nat.cast_add, mem_antidiagonal.mp hi]
  rw [h, add_smul, LinearMap.smul_apply, map_smul]

theorem act_add (A : ℕ → U →ₗ[ℝ] V) (p q : ℕ → U) :
    act A (p + q) = act A p + act A q := by
  funext n
  simp only [act, Pi.add_apply, map_add, sum_add_distrib]

theorem add_act (A B : ℕ → U →ₗ[ℝ] V) (p : ℕ → U) :
    act (A + B) p = act A p + act B p := by
  funext n
  simp only [act, Pi.add_apply, LinearMap.add_apply, sum_add_distrib]

theorem deriv_sub (p q : ℕ → U) :
    deriv (p-q) = deriv p - deriv q := by
  funext n
  simp only [deriv, Pi.sub_apply, smul_sub]

theorem act_sub (A : ℕ → U →ₗ[ℝ] V) (p q : ℕ → U) :
    act A (p-q) = act A p - act A q := by
  funext n
  simp only [act, Pi.sub_apply, map_sub, sum_sub_distrib]

theorem sub_act (A B : ℕ → U →ₗ[ℝ] V) (p : ℕ → U) :
    act (A-B) p = act A p - act B p := by
  funext n
  simp only [act, Pi.sub_apply, LinearMap.sub_apply, sum_sub_distrib]

omit [Module ℝ U] in
theorem delay_sub (p q : ℕ → U) : delay (p-q) = delay p - delay q := by
  funext n
  cases n <;> simp [delay]


/-- Error equation for a profile derivative. A is the radial
generator, B is the generator in a tested profile direction and
C is the profile derivative of A. -/
theorem residual {p χ : ℕ → U} {A B C : ℕ → Module.End ℝ U}
    (hp : deriv p = act A p)
    (hχ : deriv χ = act C p + act A χ) :
    deriv (χ - delay (act B p)) =
      act A (χ - delay (act B p)) +
        act (C - (B + degree B)) p +
          delay (act (prod A B - prod B A) p) := by
  rw [deriv_sub, hχ, deriv_delay, degree_act, ← delay_deriv p, hp,
    act_sub, sub_act, add_act, sub_act, delay_sub,
    act_delay, act_delay, act_act, act_act]
  abel

#print axioms triple
#print axioms act_act
#print axioms degree_act
#print axioms residual
end ADM.DustSeries
