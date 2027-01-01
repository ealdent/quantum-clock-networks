import InvariantPhaseDerivative
import HJMeasureWeighted

/-! # Bounds uniform in phase number on the full configuration space

Every bound is polynomial in fixed integrated local densities. This
lets the same sequence work for every polynomial-integrable sampling
measure, even when the metric is allowed to approach degeneracy. -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation Filter InvariantPhase
open scoped Topology
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 185000

def eps (n : ℕ) := (n:ℝ)⁻¹

theorem eps_nonneg (n : ℕ) : 0 ≤ eps n := by unfold eps; positivity

theorem eps_le (n : ℕ) : eps n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with e|h
  · simp [eps,e]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast h : (1:ℝ) ≤ n)

theorem eps_tendsto : Tendsto eps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem eps_bound : Majorized (fun n _ => (eps n:ℂ)) := by
  refine ⟨.lit 1,fun n z => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (eps_nonneg n)]
  exact eps_le _

def boundedBy (r : ℕ → ℝ) (P : ℕ → L) (b : L) : Prop :=
  ∀ n z x, (r n * eval x (region.read z (P n)))^2 ≤ eval x (region.read z b)

theorem both_bounds {C S : ℕ → L} {b : L} (h : ∀ n, C n ^ 2 + S n ^ 2 = b) :
    boundedBy (fun _ => 1) C b ∧ boundedBy (fun _ => 1) S b := by
  constructor <;> intro n z x <;>
    simp only [← h n,map_add,map_pow,one_mul]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem phase_bounds :
    boundedBy (fun _ => 1) Cn (f^2) ∧ boundedBy (fun _ => 1) Sn (f^2) :=
  both_bounds InvariantPhase.norm_sq

theorem derivative_bounds :
    boundedBy eps dCn (4*scalar^2 + 1) ∧ boundedBy eps dSn (4*scalar^2 + 1) := by
  have h (n : ℕ) (z : Q) (x : Point) :
      (eps n * eval x (region.read z (dCn n)))^2 +
      (eps n * eval x (region.read z (dSn n)))^2 ≤
      eval x (region.read z (4*scalar^2+1)) := by
    have he := congrArg (fun d => eval x (region.read z d)) (slope_sq n)
    simp only [map_add,map_mul,map_ofNat,map_natCast,map_pow] at he
    simp only [map_add,map_mul,map_ofNat,map_one,map_pow,mul_pow (eps n),← mul_add,he]
    rw [mul_add]
    refine add_le_add (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (eps_nonneg n) (eps_le n))) ?_
    rw [← mul_pow]
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · rw [eps,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_pow]
  exact ⟨fun n z x => (le_add_of_nonneg_right (sq_nonneg _)).trans (h n z x),
    fun n z x => (le_add_of_nonneg_left (sq_nonneg _)).trans (h n z x)⟩

theorem boundedBy.integrated {r : ℕ → ℝ} {P : ℕ → L} {b : L}
    (h : boundedBy r P b) (a : L) :
    Majorized (fun n z => (r n:ℂ) * (region.calculus.value z (a * P n):ℂ)) := by
  refine ⟨.atom (a^2+b+1),fun n z => ?_⟩
  let A := region.read z a
  let B := region.read z b
  let F := (r n) • region.read z (P n)
  have he (x : Point) : eval x F ^ 2 ≤ eval x B := by
    rw [show F = r n • region.read z (P n) from rfl,map_smul,smul_eq_mul]
    exact h n z x
  have h₁ := avg_pos (A^2+B+1+A*F) (fun x => by
    simp only [map_add,map_mul,map_pow,map_one]
    nlinarith [he x,sq_nonneg (eval x A + eval x F),sq_nonneg (eval x A)])
  have h₂ := avg_pos (A^2+B+1-A*F) (fun x => by
    simp only [map_sub,map_add,map_mul,map_pow,map_one]
    nlinarith [he x,sq_nonneg (eval x A - eval x F),sq_nonneg (eval x A)])
  rw [map_add] at h₁
  rw [map_sub] at h₂
  dsimp only
  rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
  change |r n * avg (region.read z (a * P n))| ≤ avg (region.read z (a^2+b+1))
  simp only [map_mul (region.read z),map_add (region.read z),map_pow (region.read z),
    map_one (region.read z)]
  have hh : r n * avg (A * region.read z (P n)) = avg (A * F) := by
    rw [show F = r n • region.read z (P n) from rfl,mul_smul_comm,map_smul,smul_eq_mul]
  change |r n * avg (A * region.read z (P n))| ≤ avg (A^2+B+1)
  rw [hh]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms eps_le
#print axioms eps_tendsto
#print axioms phase_bounds
#print axioms derivative_bounds
#print axioms boundedBy.integrated
end ADM.Quantum.Invariant
