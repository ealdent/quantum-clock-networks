import GravInsertionCost

/-! # An ordinary sequence of scalar samples represents each variance polynomial optimally -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

def average (n : ℕ) : ℂ[X] →ₗ[ℂ] P :=
  (n:ℂ)⁻¹ • ∑ i ∈ Finset.range n, probeAt (Moments.axis i)

theorem average_apply (n : ℕ) (q : ℂ[X]) : average n q = (n:ℂ)⁻¹ • probeSum q n := by
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,probeSum]

variable {n : ℕ}

theorem average_poly (hn : n ≠ 0) (q : ℂ[X]) : poly (average n q) = q := by
  rw [average_apply,map_smul,probeSum_poly,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]

theorem central (a : ℝ) (x : P) :
    moment a (adj (x - lit (moment a x)) * (x - lit (moment a x))) =
      moment a (adj x * x) - conj (moment a x) * moment a x := by
  rw [map_sub,adj_lit,sub_mul,mul_sub,mul_comm _ (lit _),lit_mul,lit_mul,
    map_sub,map_sub,map_smul,map_smul,map_sub,moment_lit,moment_adj,smul_eq_mul,smul_eq_mul]
  ring

theorem centered_sum (a : ℝ) (q : ℂ[X]) (n : ℕ) :
    errorSum a q n = probeSum q n - lit (moment a (probeSum q n)) := by
  rw [← poly_eval,probeSum_poly,eval_smul,smul_eq_mul,errorSum]
  simp only [residual,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,probeSum]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  exact HalfFock.ext fun _ => rfl

theorem average_square (a : ℝ) (q : ℂ[X]) (hn : n ≠ 0) :
    moment a (adj (average n q) * average n q) =
      (n:ℂ)⁻¹ * diagonal a q + conj (q.eval ((a:ℂ)^2)) * q.eval ((a:ℂ)^2) := by
  have e := errorSum_var a q n
  rw [centered_sum,central] at e
  have k : moment a (probeSum q n) = n * q.eval ((a:ℂ)^2) := by
    rw [← poly_eval,probeSum_poly,eval_smul,smul_eq_mul]
  rw [k,map_mul (starRingEnd ℂ),map_natCast (starRingEnd ℂ)] at e
  rw [average_apply,map_smulₛₗ,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,map_inv₀ (starRingEnd ℂ),map_natCast (starRingEnd ℂ),sub_eq_iff_eq_add.mp e]
  have he : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

theorem uniform (a : ℝ) (q : ℂ[X]) (hn : n ≠ 0) (c : P) :
    ‖moment a (average n q * c) - q.eval ((a:ℂ)^2) * moment a c‖^2 ≤
      (n:ℝ)⁻¹ * ((moment a (adj (unitLift q) * unitLift q)).re *
                   (moment a (adj c * c)).re) := by
  have h := cost a q n c
  have he : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let z := q.eval ((a:ℂ)^2)
  have t : moment a (average n q * c) - z * moment a c =
      (n:ℂ)⁻¹ * (moment a (c*probeSum q n) - (n:ℂ)*z*moment a c) := by
    rw [average_apply,smul_mul_assoc,mul_comm (probeSum q n),map_smul,smul_eq_mul]
    field_simp
  rw [t,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  have hp : 0 ≤ (moment a (adj c*c)).re := by rw [square_norm]; exact sq_nonneg _
  have hl : (diagonal a q).re ≤ (moment a (adj (unitLift q) * unitLift q)).re := by
    rw [diagonal,Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  calc
    _ = (n:ℝ)⁻¹ * ((diagonal a q).re * (moment a (adj c*c)).re) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hp) (by positivity)
#print axioms average_apply
#print axioms average_poly
#print axioms central
#print axioms centered_sum
#print axioms average_square
#print axioms uniform
end ADM.Quantum.HalfFock.Insertion
