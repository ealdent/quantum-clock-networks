import SplitFlatKinWard

/-! # A nonzero diagonal projection of the displaced kinetic vector -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


variable (x : Cell n) (a : Vec ℝ) (d : ℝ)

private def factor (n : ℕ) (d : ℝ) (p : Bool) := d * (if p then -count n else count n)

private theorem translated (p : Bool) (P : Chart n Slot) :
    Repeat.act (mode x a p) (P.wick (Semi.displaced (Fock n) (diagStep n) d)) =
      (factor n d p : ℂ) •
        (traced (axis x a (!p)) P).wick (Semi.displaced (Fock n) (diagStep n) d) := by
  have h : Varies (Semi.displaced (Fock n) (diagStep n) d) (mode x a p)
      (fun y => factor n d p * axis x a (!p) y) := by
    intro y
    rw [Semi.displaced_φ, map_add, map_smul, act_right, smul_zero, zero_add, map_smul,
      varies x a p y, smul_smul]
    simp only [factor, mul_assoc, Complex.ofReal_mul]
  rw [h.wick, wick_linear]

private theorem response (p q : Bool) (P : Chart n Slot) :
    vacuum (Repeat.act (mode x a p) (Repeat.act (mode x a q)
      (P.wick (Semi.displaced (Fock n) (diagStep n) d)))) =
        ((factor n d q * (factor n d p *
          (traced (axis x a (!p)) (traced (axis x a (!q)) P)).eval (diagStep n)) : ℝ) : ℂ) := by
  rw [translated, map_smul, translated, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    vac_displaced, Complex.ofReal_mul, Complex.ofReal_mul]

private theorem re_diff_diff (P : Chart n Slot) :
    (vacuum (diff x a (diff x a (P.wick (Semi.displaced (Fock n) (diagStep n) d))))).re =
      (d * count n)^2 *
        ((traced (axis x a true) (traced (axis x a true) P)).eval (diagStep n) -
         (traced (axis x a false) (traced (axis x a false) P)).eval (diagStep n)) := by
  simp only [diff_eq, map_add, map_smul, smul_eq_mul, response]
  simp [factor, Complex.mul_re, Complex.mul_im]
  ring

theorem square_response (ha : ∑ i, a i = 0) :
    (Grid.gram (square x a 1) (value n d kinetic)).re =
      -(d^2 * count n * pair a a) / 2 := by
  have h := re_diff_diff x a d (grid n kinetic)
  rw [ward, momentum_hessian x a ha, metric_hessian, sub_zero] at h
  have hc := (count_pos n).ne'
  rw [show (d * count n)^2 * ((count n)⁻¹ * (2 * pair a a)) = 2 * (d^2 * count n * pair a a)
    by field_simp] at h
  simp [Complex.mul_re] at h
  unfold value
  linarith

#print axioms square_response

end ADM.Split.FlatPair.Kin
