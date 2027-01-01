import LapsePhasePair

/-! # Position quadratures and the measured matrix elements -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

variable {l m : R} (P : Patch l m)

/-- Fixed smooth test functions determined only by the lapse pair. -/
def Patch.C (n : ℕ) := P.w * co (rotor P.b) n
def Patch.S (n : ℕ) := P.w * si (rotor P.b) n

def Patch.K := 2 * ceiling (rotor P.b) P.i P.e

theorem Patch.K_nn : 0 ≤ P.K :=
  mul_nonneg (by norm_num) (ceiling_nonneg _ _ _)

theorem Patch.initial : P.C 0 = P.w ∧ P.S 0 = 0 := ⟨mul_one _,mul_zero _⟩

theorem Patch.squares (n : ℕ) : P.C n * P.C n + P.S n * P.S n = P.w * P.w := by
  calc
    _ = P.w * P.w * (co (rotor P.b) n * co (rotor P.b) n +
      si (rotor P.b) n * si (rotor P.b) n) := by unfold Patch.C Patch.S; ring
    _ = _ := by rw [circle,mul_one]

def Patch.powerAt (A : R →ₗ[ℝ] ℝ) (n : ℕ) :=
  (A (P.C n))^2 + (A (P.S n))^2

theorem Patch.budget (A : R →ₗ[ℝ] ℝ) {B : ℝ}
    (h : ∀ p, (A p)^2 ≤ B^2 * avg (p*p)) (T : Finset ℕ) :
    ∑ n ∈ T, P.powerAt A n ≤ P.K * B ^ 2 := by
  simp only [Patch.powerAt,Finset.sum_add_distrib]
  rw [Patch.K,two_mul,add_mul]
  exact add_le_add (bessel _ _ _ A h T (.inl rfl)) (bessel _ _ _ A h T (.inr rfl))

def Patch.probes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Study R E) := P.turn.table (pulled P u)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : Study R E)

theorem Patch.skew (n : ℕ) : (P.probes u).skew (ray n) 0 =
    bracket l m u (P.S n) (P.C n) + bracket l m u (P.S n) (P.C (n+1)) +
    bracket l m u (P.S (n+1)) (P.C n) + bracket l m u (P.S (n+1)) (P.C (n+1)) := by
  rw [Patch.probes,Cayley.skew_eq,Cayley.combined,ray_step,form,form,form,form]
  rfl

theorem Patch.signal (n : ℕ) : Band.signal (P.probes u) n =
    |realPair (u.velocity l (P.C n)) (u.F (P.C n) u.ψ.val) +
      realPair (u.velocity l (P.S n)) (u.F (P.S n) u.ψ.val)| := by
  rw [← show (pulled P u).velocity 1 (co (rotor P.b) n) = u.velocity l (P.C n)
        from primary_rate P u _,← show (pulled P u).velocity 1 (si (rotor P.b) n) =
          u.velocity l (P.S n) from primary_rate P u _]
  rfl
#print axioms Patch.K_nn
#print axioms Patch.initial
#print axioms Patch.squares
#print axioms Patch.budget
#print axioms Patch.skew
#print axioms Patch.signal

end ADM.LapseShell.Phase
