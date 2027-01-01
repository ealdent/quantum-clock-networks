import TorusShellDisk

/-! # Angular orthogonality and radial comparison of Bargmann polynomials -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open Polynomial

theorem offdiag (r : ℝ) {m n : ℕ} (hne : m ≠ n) :
    (∫ z in disk r, z^m * conj (z^n) ∂plane) = 0 := by
  let t : ℝ := π / ((m:ℝ)-n)
  let a : ℂ := Complex.exp ((t:ℂ) * Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp : a^m * conj (a^n) = -1 := by
    unfold a
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_conj,← Complex.exp_add]
    simp only [map_mul,map_natCast,Complex.conj_ofReal,Complex.conj_I]
    have ht : t * ((m:ℝ)-n) = π := div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hne))
    convert Complex.exp_pi_mul_I using 2
    nth_rw 1 [← ht]
    push_cast
    ring
  let F := (disk r).indicator (fun z => z^m * conj (z^n))
  have hmeas : Measurable F :=
    (by fun_prop : Measurable (fun z : ℂ => z^m * conj (z^n))).indicator (disk_meas r)
  have h := integral_map (μ:=plane) (measurable_id.const_mul a).aemeasurable
    hmeas.aestronglyMeasurable
  change (∫ z, F z ∂plane.map (fun z => a*z)) = (∫ z, F (a*z) ∂plane) at h
  rw [plane_turn a ha] at h
  have he (z : ℂ) : F (a*z) = -(F z) := by
    simp only [F,indicator,mem_disk,norm_mul,ha,one_mul,mul_pow,map_mul]
    split
    · linear_combination (z^m * conj (z^n)) * hp
    · simp
  simp_rw [he] at h
  unfold F at h
  rw [integral_neg,integral_indicator (disk_meas r)] at h
  linear_combination h / 2

theorem single_mass (r : ℝ) (P : Polynomial ℂ) (m n : ℕ) :
    (∫ z in disk r, (P.coeff m*z^m) * conj (P.coeff n*z^n) ∂plane) =
      if m = n then ((‖P.coeff m‖^2 * (∫ z in disk r, ‖z‖^(2*m) ∂plane) : ℝ) : ℂ) else 0 := by
  by_cases h : m = n
  · subst n
    simp only [if_true,Complex.mul_conj,← Complex.sq_norm,norm_mul,norm_pow,mul_pow,← pow_mul,
        mul_comm m 2, integral_complex_ofReal, integral_const_mul]

  rw [if_neg h]
  have eq (z : ℂ) : P.coeff m*z^m * conj (P.coeff n*z^n) = P.coeff m * conj (P.coeff n) * (z^m * conj (z^n)) := by
    rw [map_mul]
    ring
  simp_rw [eq]
  rw [integral_const_mul,offdiag _ h,mul_zero]

#print axioms offdiag


def mass (f : ℂ → ℂ) (r : ℝ) := ∫ z in disk r, ‖f z‖^2 ∂plane

theorem poly_mass (P : Polynomial ℂ) (r : ℝ) :
    mass (fun z => P.eval z) r =
      ∑ m ∈ P.support, ‖P.coeff m‖^2 * (∫ z in disk r, ‖z‖^(2*m) ∂plane) := by
  have eq (z : ℂ) : ((‖P.eval z‖^2 : ℝ):ℂ) =
      ∑ m ∈ P.support, ∑ n ∈ P.support, P.coeff m*z^m * conj (P.coeff n*z^n) := by
    rw [Complex.sq_norm,← Complex.mul_conj,Polynomial.eval_eq_sum,Polynomial.sum_def,
      map_sum,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [mass,← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [eq]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum]
    · simp only [single_mass,Finset.sum_ite_eq,if_pos hm]
    exact fun _ _ => on_disk (by fun_prop) _
  exact fun _ _ => on_disk (by fun_prop) _

theorem poly_order (P : Polynomial ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    mass (fun z => P.eval z) r * plane.real (disk R) ≤
    mass (fun z => P.eval z) R * plane.real (disk r) := by
  rw [poly_mass,poly_mass,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (radial_order hr hrR (2*m)) (sq_nonneg _)

#print axioms poly_order

end ADM.Quantum.AntiWick.Infinite.Shell
