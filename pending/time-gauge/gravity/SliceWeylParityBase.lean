import SliceWeylFock
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Ring.Int.Parity

/-! # Energy squared modulo two in the ring of real algebraic integers -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Parity
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- A linear integer representative of the square norm modulo two. -/
def flux (P : Momentum) : ℤ := ∑ i, P i

private theorem integral_int (n : ℤ) : IsIntegral ℤ (n:ℝ) := by
  simpa only [algebraMap_int_eq] using (isIntegral_algebraMap (R:=ℤ) (A:=ℝ) (x:=n))

theorem rat_integer {r : ℚ} (h : IsIntegral ℤ (r:ℝ)) : ∃ n : ℤ, (n:ℚ) = r := by
  have he : IsIntegral ℤ r :=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp h
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral he
  exact ⟨n,by simpa using hn⟩

theorem half_even {n : ℤ} (h : IsIntegral ℤ ((n:ℝ) / 2)) : Even n := by
  have hr : IsIntegral ℤ (((n:ℚ)/2:ℚ):ℝ) := by push_cast; exact h
  obtain ⟨m,hm⟩ := rat_integer hr
  refine ⟨m,?_⟩
  have hq : (n:ℚ) = m+m := by linarith
  exact_mod_cast hq

private theorem sq_defect (n : ℤ) : IsIntegral ℤ (((n:ℝ)^2 - n) / 2) := by
  obtain ⟨m,hm⟩ := Int.even_mul_pred_self n
  have h : (n:ℝ) * (n-1) = m+m := by exact_mod_cast hm
  rw [show ((n:ℝ)^2 - n) / 2 = m by linarith]
  exact integral_int m

theorem omega_sq (P : Momentum) : (omega P)^2 = ∑ i, (P i:ℝ)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem omega_integral (P : Momentum) : IsIntegral ℤ (omega P) := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [omega_sq]
  exact IsIntegral.sum _ (fun i _ => (integral_int (P i)).pow 2)

theorem omega_parity (P : Momentum) :
    IsIntegral ℤ (((omega P)^2 - (flux P:ℝ)) / 2) := by
  rw [omega_sq,flux,Int.cast_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  exact IsIntegral.sum _ (fun i _ => sq_defect _)

/-- The cross term in the squared energy contributes a product of integral elements. -/
theorem occupation (μ : Occ) :
    IsIntegral ℤ (total μ) ∧ IsIntegral ℤ (((total μ)^2 - (flux (charge μ):ℝ)) / 2) := by
  induction μ using Multiset.induction_on with
  | empty =>
    simp only [total,charge,Multiset.map_zero,Multiset.sum_zero,flux,Pi.zero_apply,
      Finset.sum_const_zero,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,zero_div]
    exact ⟨isIntegral_zero,isIntegral_zero⟩
  | @cons k μ ih =>
    let P := (code.symm k).1
    have ht : total (k ::ₘ μ) = omega P + total μ := by simp [total,P]
    have hp : flux (charge (k ::ₘ μ)) = flux P + flux (charge μ) := by
      simp [charge,flux,P,Finset.sum_add_distrib]
    rw [ht,hp,Int.cast_add]
    refine ⟨(omega_integral P).add ih.1,?_⟩
    convert ((omega_parity P).add ih.2).add ((omega_integral P).mul ih.1) using 1
    ring

theorem difference (μ ν : Occ) :
    IsIntegral ℤ (total μ - total ν) ∧
      IsIntegral ℤ (((total μ - total ν)^2 -
        ((flux (charge μ) - flux (charge ν) : ℤ):ℝ)) / 2) := by
  obtain ⟨hm,hm'⟩ := occupation μ
  obtain ⟨hn,hn'⟩ := occupation ν
  refine ⟨hm.sub hn,?_⟩
  rw [Int.cast_sub]
  convert ((hm'.add hn').sub (hm.mul hn)).add (integral_int (flux (charge ν))) using 1
  ring

#print axioms rat_integer
#print axioms half_even
#print axioms omega_parity
#print axioms occupation
#print axioms difference
end ADM.Slice.Tidal.Fock.Parity
