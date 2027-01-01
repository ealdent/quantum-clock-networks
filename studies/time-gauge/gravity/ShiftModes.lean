import ShiftSeries

/-! # The spatial response of a density at every integer frequency -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

def partner (k : ℕ) : R :=
  ⟨fun x => Real.cos ((k : ℝ) * x 0),
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : I))).cos, by
      intro i x
      by_cases h : i = 0 <;> simp [axis, h, mul_add, Real.cos_add_nat_mul_two_pi]⟩

theorem partner_eval (k : ℕ) (x : Point) :
    eval x (partner k) = Real.cos ((k : ℝ) * x 0) := rfl

private theorem line (k : ℕ) (x : Point) :
    HasDerivAt (fun t : ℝ => (k : ℝ) * (x + t • axis 0) 0) (k : ℝ) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis, if_true, mul_one] using
    ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (k : ℝ)

theorem d_mode (k : ℕ) : chart.d 0 (mode k) = (k : ℝ) • partner k := by
  apply eval_ext
  intro x
  have h := (hasDerivAt_axis 0 (mode k) x 0).unique (line k x).sin
  simp only [zero_smul, add_zero] at h
  rw [h, map_smul, partner_eval, smul_eq_mul, mul_comm]

theorem d_partner (k : ℕ) : chart.d 0 (partner k) = -(k : ℝ) • mode k := by
  apply eval_ext
  intro x
  have h := (hasDerivAt_axis 0 (partner k) x 0).unique (line k x).cos
  simp only [zero_smul, add_zero] at h
  rw [h,map_smul,mode_eval,smul_eq_mul]
  ring

def test (r : ℝ) (f : R) : R →ₗ[ℝ] R where
  toFun h := -(chart.d 0 f * h) - (1+r) • (f * chart.d 0 h)
  map_add' a b := by rw [map_add,mul_add,mul_add,smul_add]; abel
  map_smul' t h := by
    rw [RingHom.id_apply,Derivation.map_smul,mul_smul_comm,mul_smul_comm,smul_comm (1+r),
      smul_sub,smul_neg]

theorem rates (r : ℝ) (n : ℕ) :
    test r (mode n) (partner n) - test r (partner n) (mode n) =
      ((n:ℝ)*r) • (1:R) := by
  apply eval_ext
  intro x
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,d_mode,d_partner,map_sub,map_mul,map_smul,
    map_neg,smul_eq_mul,map_one,mode_eval,partner_eval]
  linear_combination (n:ℝ)*r * Real.sin_sq_add_cos_sq ((n:ℝ)*x 0)

theorem by_parts (r : ℝ) (f h w : R) :
    avg (f * (h * chart.d 0 w - (r • chart.d 0 h) * w)) = avg (test r f h * w) := by
  have h0 := stokes 0 (f * h * w)
  have eq : f * (h * chart.d 0 w - (r • chart.d 0 h) * w) =
      test r f h * w + chart.d 0 (f * h * w) := by
    apply eval_ext
    intro x
    simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Derivation.leibniz,smul_eq_mul,
      map_neg,map_sub,map_add,map_mul,map_smul]
    ring
  rw [eq,map_add,h0,add_zero]

theorem hit_formula {A : L} {r : ℝ} (hA : DensityFactor A r) (f h : R) :
    Reciprocal.hit A h f =
      (-Complex.I) • atom (Reciprocal.smear A (test r f h)) := by
  apply Subtype.ext
  funext z
  rw [Reciprocal.hit_at hA,by_parts,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,atom_apply]
  change _ = -Complex.I * (avg (region.read z _):ℂ)
  rw [Reciprocal.smear,map_mul (region.read z),Region.read_const]

def UnitBound (x : R) : Prop := ∀ y, |eval y x| ≤ 1

theorem mode_bound (n : ℕ) : UnitBound (mode n) := fun _ => Real.abs_sin_le_one _
theorem partner_bound (n : ℕ) : UnitBound (partner n) := fun _ => Real.abs_cos_le_one _

theorem mode_deriv (n : ℕ) (x : Point) : |eval x (chart.d 0 (mode n))| ≤ (n:ℝ) := by
  rw [d_mode,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (partner_bound n x)

theorem partner_deriv (n : ℕ) (x : Point) : |eval x (chart.d 0 (partner n))| ≤ (n:ℝ) := by
  rw [d_partner,map_smul,smul_eq_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (mode_bound n x)

#print axioms d_mode
#print axioms d_partner
#print axioms rates
#print axioms by_parts
#print axioms hit_formula
#print axioms mode_bound
#print axioms partner_bound
#print axioms mode_deriv
#print axioms partner_deriv
end ADM.Quantum.ShiftBound
