import GowdyBackPolynomial

/-! # A genuine endomorphism on the residual-translation kernel -/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial
open MvPolynomial
variable {ι : Type*} [Fintype ι] (B : Frame ι)

def R := B.translation q d
def J := B.translation q p

abbrev physical := LinearMap.ker (J B)

theorem J_eq : J B = (-Complex.I) • R B := by
  unfold J R Frame.translation
  rw [smul_comm (-Complex.I) ((1:ℝ)/2)]
  simp only [p,smul_add,Finset.smul_sum,smul_mul_assoc,mul_smul_comm]

theorem rotates_q : B.Rotates (R B) q := B.rotates_q weyl

theorem rotates_p : B.Rotates (R B) p := by
  intro i
  have e := B.rotates_d weyl i
  rw [p,ad_csmul,R,e,Frame.rotate,Frame.rotate,p,smul_comm]

theorem kernel_iff (ψ : Domain ι) : ψ ∈ physical B ↔ R B ψ = 0 := by
  rw [physical,LinearMap.mem_ker,J_eq,LinearMap.smul_apply,smul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)

theorem one_physical : (1 : Domain ι) ∈ physical B := by
  rw [kernel_iff,R,B.ordered weyl,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [Module.End.mul_apply,d_apply,pderiv_one,map_zero]

theorem periodic_iff_physical {t : ℝ} (ht : 0 < t) (ψ : Domain ι) :
    Function.Periodic (fun x => (B.packet q p).gamma (t,x) ψ) period ↔ ψ ∈ physical B :=
  B.periodic_iff q p ht ψ

theorem field_translates (t x : ℝ) :
    ad (J B) ((B.packet q p).phi (t,x)) =
      (-Complex.I) • (B.packet q p).grad (t,x) := by
  rw [J_eq,ad_swap,ad_csmul,ad_swap,smul_neg,neg_neg,Frame.translates (rotates_q B) (rotates_p B)]

theorem mean_commutes {t : ℝ} (ht : 0 < t) :
    J B * (B.packet q p).meanChange t = (B.packet q p).meanChange t * J B := by
  have e := (ad_zero _ _).mp (Frame.mean_commutes (rotates_q B) (rotates_p B) ht)
  rw [J_eq,smul_mul_assoc,mul_smul_comm,e]

theorem mean_physical {t : ℝ} (ht : 0 < t) {ψ : Domain ι} (hψ : ψ ∈ physical B) :
    (B.packet q p).meanChange t ψ ∈ physical B :=
  (kernel_iff B _).mpr
    (Frame.mean_preserves (rotates_q B) (rotates_p B) ht ((kernel_iff B _).mp hψ))

/-- Change in the circle mean of γ since areal time 1. -/
def meanObservable {t : ℝ} (ht : 0 < t) : Module.End ℂ (physical B) :=
  ((B.packet q p).meanChange t).restrict (fun _ hψ => mean_physical B ht hψ)

theorem meanObservable_apply {t : ℝ} (ht : 0 < t) (ψ : physical B) :
    (meanObservable B ht ψ).1 = (B.packet q p).meanChange t ψ.1 := rfl

#print axioms J_eq
#print axioms one_physical
#print axioms periodic_iff_physical
#print axioms field_translates
#print axioms mean_commutes
#print axioms meanObservable
#print axioms meanObservable_apply
end Polynomial
end ADM.Gowdy.Back
