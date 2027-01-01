import SliceWeylPower

/-! # Finite energy moments of a spatial profile. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000

theorem wave_neg (k : Momentum) : wave (-k) = -wave k := by
  ext i
  simp [wave]

theorem wave_ne (h : k ≠ 0) : wave k ≠ 0 := by
  intro he
  apply h
  ext i
  simpa [wave] using congrFun he i

theorem area_nonneg (p : Profile δ) (k : Momentum) : 0 ≤ area p k :=
  Finset.prod_nonneg fun i _ => p.nonneg (k i)

theorem area_neg (p : Profile δ) (k : Momentum) : area p (-k) = area p k := by
  simp [area,p.even]

theorem norm_sq (k : Momentum) : omega k ^ 2 = Projector.sq (wave k) := Scalar.omega_sq k

theorem energy_nonneg (k : Momentum) : 0 ≤ omega k := Real.sqrt_nonneg _

theorem energy_pos (h : k ≠ 0) : 0 < omega k := Real.sqrt_pos.2 (sq_pos (wave_ne h))

theorem energy_neg (k : Momentum) : omega (-k) = omega k := by
  simp [omega]

theorem area_sum (p : Profile δ) : Summable (area p) := by
  apply Complex.summable_ofReal.mp
  simp only [area,Complex.ofReal_prod]
  exact Scalar.product_sum (a:=fun _ n => (p.a n:ℂ))
    (fun _ => Complex.summable_ofReal.mpr p.summable)

theorem powers_sum (p : Profile δ) {d : I → ℕ} (h : ∀ i, d i ≤ 4) : Summable (powers p d) :=
  Scalar.product_sum (a:=fun i n => (n:ℂ)^d i * (p.a n:ℂ)) (fun i => p.power_sum (h i))

theorem area_four (p : Profile δ) :
    Summable (fun k => omega k ^ 4 * area p k) := by
  apply Complex.summable_ofReal.mp
  simp only [show ∀ v : ℝ, v ^ 4 = v ^ 2 * v ^ 2 by intro v; ring,
    Scalar.omega_sq,Finset.sum_mul,Finset.mul_sum,Complex.ofReal_sum]
  apply summable_sum
  intro i _
  apply summable_sum
  intro j _
  let d : I → ℕ := fun m => hit i m + hit i m + hit j m + hit j m
  have h (m : I) : d m ≤ 4 := by
    dsimp [d]
    have := hit_le i m
    have := hit_le j m
    omega
  refine (powers_sum p h).congr (fun k => ?_)
  simp only [d,power_formula,pow_add,Finset.prod_mul_distrib,mono,wave,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_intCast]
  ring

def weight (p : Profile δ) (k : Momentum) := omega k ^ 3 * area p k

theorem weight_nonneg (p : Profile δ) (k : Momentum) : 0 ≤ weight p k :=
  mul_nonneg (pow_nonneg (energy_nonneg k) _) (area_nonneg p k)

theorem weight_sum (p : Profile δ) : Summable (weight p) := by
  refine Summable.of_nonneg_of_le (weight_nonneg p) (fun k => ?_) ((area_sum p).add (area_four p))
  change omega k ^ 3 * area p k ≤ area p k + omega k ^ 4 * area p k
  rw [← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (area_nonneg p k)
  rcases le_total (omega k) 1 with h|h
  · exact (pow_le_one₀ (energy_nonneg k) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h (by decide : 3 ≤ 4)).trans (le_add_of_nonneg_left zero_le_one)
#print axioms wave_neg
#print axioms wave_ne
#print axioms area_nonneg
#print axioms area_neg
#print axioms norm_sq
#print axioms energy_nonneg
#print axioms energy_pos
#print axioms energy_neg
#print axioms area_sum
#print axioms powers_sum
#print axioms area_four
#print axioms weight_nonneg
#print axioms weight_sum

end Tidal

end ADM.Slice
