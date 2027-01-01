import HJAlgebra

/-!
# Volume exponentiation on polynomial waves, one configuration at a time

All operators act on polynomials before the scalar sums are taken.
The hypotheses on the operator are exact identities on the common domain.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

namespace VolumeSeries

def coeff (t : ℂ) (n : ℕ) := t^n / (n.factorial : ℂ)

theorem coeff_sum (t : ℂ) : HasSum (coeff t) (Complex.exp t) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.exp_series_hasSum_exp' t).congr_fun ?_
  intro n
  rw [coeff, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem coeff_step (t : ℂ) (n : ℕ) :
    coeff t (n+1) * ((n:ℂ)+1) = t * coeff t n := by
  rw [coeff, coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n:ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hf : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem coeff_mul (t v : ℂ) (n : ℕ) : coeff t n * v^n = coeff (t*v) n := by
  rw [coeff, coeff, mul_pow, div_mul_eq_mul_div]

theorem coeff_expand (t v a b d : ℂ) (n : ℕ) :
    coeff t (n+2) * (v^(n+2)*a + ((n:ℂ)+2)*v^(n+1)*b +
      ((n:ℂ)+2)*((n:ℂ)+1)/2*v^n*d) =
    coeff (t*v) (n+2)*a + coeff (t*v) (n+1)*(t*b) + coeff (t*v) n*(t^2/2*d) := by
  have hs : coeff t (n+2)*((n:ℂ)+2) = t * coeff t (n+1) := by
    convert coeff_step t (n+1) using 2
    push_cast
    ring
  rw [← coeff_mul, ← coeff_mul, ← coeff_mul]
  calc
    _ = coeff t (n+2)*v^(n+2)*a + (coeff t (n+2)*((n:ℂ)+2))*v^(n+1)*b +
        (coeff t (n+2)*((n:ℂ)+2))*((n:ℂ)+1)/2*v^n*d := by ring
    _ = _ := by rw [hs, mul_assoc t _ ((n:ℂ)+1), coeff_step]; ring

theorem sum_of_expansion (t v a b d : ℂ) (F : ℕ → ℂ) (h₀ : F 0 = a)
    (h₁ : F 1 = v*a+b)
    (hs : ∀ n : ℕ, F (n+2) = v^(n+2)*a + ((n:ℂ)+2)*v^(n+1)*b +
      ((n:ℂ)+2)*((n:ℂ)+1)/2*v^n*d) :
    HasSum (fun n => coeff t n * F n) (Complex.exp (t*v) * (a+t*b+t^2/2*d)) := by
  have e := coeff_sum (t*v)
  have s₁ := (hasSum_nat_add_iff' 1).mpr e
  have s₂ := (hasSum_nat_add_iff' 2).mpr e
  have s := ((s₂.mul_right a).add (s₁.mul_right (t*b))).add (e.mul_right (t^2/2*d))
  apply (hasSum_nat_add_iff' 2).mp
  have h := s.congr_fun (g := fun n => coeff t (n+2)*F (n+2))
    (fun n => by simp only [hs]; exact coeff_expand t v a b d n)
  convert h using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h₀, h₁, coeff,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_one, pow_zero, div_one]
  ring

abbrev B := mult metric.v

def shift (t : ℂ) (A : Module.End ℂ Wave) : Module.End ℂ Wave :=
  A + t • br A B + (t^2/2) • br (br A B) B

variable (A : Module.End ℂ Wave) (p : Wave) (z : Q)

theorem step : (A (B p)).val z = (volume.val z : ℂ) * (A p).val z + (br A B p).val z := by
  have e : (B (A p)).val z = (volume.val z : ℂ) * (A p).val z := mult_apply _ _ _
  rw [br_apply, Submodule.coe_sub, Pi.sub_apply, e]
  ring

theorem expansion (h : br (br (br A B) B) B = 0) (n : ℕ) :
    (A ((B^(n+2)) p)).val z =
      (volume.val z : ℂ)^(n+2) * (A p).val z +
      ((n:ℂ)+2) * (volume.val z : ℂ)^(n+1) * (br A B p).val z +
      ((n:ℂ)+2)*((n:ℂ)+1)/2 * (volume.val z : ℂ)^n * (br (br A B) B p).val z := by
  induction n generalizing p with
  | zero =>
    rw [pow_two, Module.End.mul_apply, step, step, step]
    push_cast
    ring
  | succ n ih =>
    rw [pow_succ B (n+2), Module.End.mul_apply, ih, step, step, step,
      h, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply]
    push_cast
    ring

theorem operator_sum (t : ℂ) (h : br (br (br A B) B) B = 0) :
    HasSum (fun n : ℕ => t^n / (n.factorial : ℂ) * (A ((B^n) p)).val z)
      (Complex.exp (t * (volume.val z : ℂ)) * (shift t A p).val z) := by
  simp only [shift, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_of_expansion t _ _ _ _ (fun n => (A ((B^n) p)).val z) ?_ ?_ (expansion A p z h)
  · simp only [pow_zero, Module.End.one_apply]
  · simp only [pow_one, step]

theorem comm_sum (t : ℂ) (h : br A B = 0) :
    HasSum (fun n : ℕ => t^n / (n.factorial : ℂ) * (A ((B^n) p)).val z)
      (Complex.exp (t * (volume.val z : ℂ)) * (A p).val z) := by
  have hz : br (0 : Module.End ℂ Wave) B = 0 := by
    apply LinearMap.ext
    intro q
    rw [br_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_zero]
  have e := operator_sum A p z t (by rw [h, hz, hz])
  rw [shift, h, hz, smul_zero, smul_zero, add_zero, add_zero] at e
  exact e

theorem wave_sum (t : ℂ) :
    HasSum (fun n : ℕ => t^n / (n.factorial : ℂ) * ((B^n) p).val z)
      (Complex.exp (t * (volume.val z : ℂ)) * p.val z) := by
  have h : br (1 : Module.End ℂ Wave) B = 0 := by
    apply LinearMap.ext
    intro q
    rw [br_apply, Module.End.one_apply, Module.End.one_apply, sub_self, LinearMap.zero_apply]
  exact comm_sum 1 p z t h

/-- Polynomial cutoffs with precisely the same index for the wave and every operator. -/
def approx (t : ℂ) (p : Wave) (k : ℕ) : Wave :=
  ∑ n ∈ Finset.range k, (t^n / (n.factorial : ℂ)) • (B^n) p

theorem tendsto_of_sum (t a : ℂ)
    (h : HasSum (fun n : ℕ => t^n / (n.factorial : ℂ) * (A ((B^n) p)).val z) a) :
    Tendsto (fun k => (A (approx t p k)).val z) atTop (𝓝 a) := by
  simpa only [approx, map_sum, map_smul, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] using h.tendsto_sum_nat

theorem tendsto_wave (t : ℂ) :
    Tendsto (fun k => (approx t p k).val z) atTop
      (𝓝 (Complex.exp (t * (volume.val z : ℂ)) * p.val z)) :=
  tendsto_of_sum 1 p z t _ (wave_sum p z t)

#print axioms expansion
#print axioms operator_sum
#print axioms comm_sum
#print axioms wave_sum
#print axioms tendsto_of_sum
#print axioms tendsto_wave
end VolumeSeries
end ADM.Quantum.HJ
