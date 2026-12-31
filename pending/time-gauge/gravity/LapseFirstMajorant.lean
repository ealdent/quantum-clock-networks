import LapseFirstEdge

/-! # Spatial mass of a localized Fejér kernel by two Bessel estimates -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable (t : Turn) (i : Fin 3) (e : R) (x y : Point)

def powerSum (W : R) (N : ℕ) (b : ℕ → ℝ) :=
  sectionSum W (co t) (range N) b ^ 2 + sectionSum W (si t) (range N) b ^ 2

def majorant (N : ℕ) : R :=
  powerSum t (window t i e) N (uC t x) + powerSum t (window t i e) N (uS t x)

theorem mass_majorant (N : ℕ) :
    avg (majorant t i e x N) ≤ (N:ℝ) * ceiling t i e := by
  have h : (∑ n ∈ range N, uC t x n ^ 2) + ∑ n ∈ range N, uS t x n ^ 2 = (N:ℝ) := by
    simp only [← sum_add_distrib,pow_two,norm_spin,sum_const,card_range,nsmul_eq_mul,mul_one]
  simp only [majorant,powerSum,map_add,pow_two]
  exact (add_le_add (synth t i e _ (uC t x)) (synth t i e _ (uS t x))).trans_eq
    (by rw [← add_mul,h])

theorem trig_sq (a b c d : ℝ) :
    (a + d)^2 + (b - c)^2 ≤ 2 * (a^2+b^2+(c^2+d^2)) := by
  nlinarith only [sq_nonneg (a-d),sq_nonneg (b+c)]

theorem point_majorant (N : ℕ) :
    (eval y (window t i e))^2 * square (dot t x y) (det t x y) N ≤
    2 * eval y (majorant t i e x N) := by
  let W := window t i e
  let X := sectionSum W (co t) (range N) (uC t x)
  let Y := sectionSum W (si t) (range N) (uC t x)
  let U := sectionSum W (co t) (range N) (uS t x)
  let V := sectionSum W (si t) (range N) (uS t x)
  have hd : eval y W * (∑ n ∈ range N, dot t x y n) = eval y X + eval y V := by
    simp only [X,V,sectionSum,dot,uC,uS,map_sum,map_smul,smul_eq_mul,map_mul,
      mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  have he : eval y W * (∑ n ∈ range N, det t x y n) = eval y Y - eval y U := by
    simp only [Y,U,sectionSum,det,uC,uS,map_sum,map_smul,smul_eq_mul,map_mul,
      mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    ring
  rw [square,mul_add,← mul_pow,← mul_pow,hd,he]
  simp only [majorant,powerSum,map_add,map_pow]
  exact trig_sq _ _ _ _

#print axioms mass_majorant
#print axioms trig_sq
#print axioms point_majorant

end ADM.LapseShell.First
