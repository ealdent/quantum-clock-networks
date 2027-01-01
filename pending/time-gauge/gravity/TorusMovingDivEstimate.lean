import TorusMovingDivNorm

/-! # Bounds for arbitrary displacements, including finite changes of base point -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology
open TorusStaticKin (reduce)
open TorusLapse (Cap)
open TorusAtlas (Atlas Ball)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1150000

variable {s c ε m n : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {A B P X Y : Tensor R} {v : Vec R} {f : R}

namespace Div

theorem inverse_cap {q : Q} (hq : ∀ x, Cap x ((g q).q-delta) (1/256000)) :
    ∀ x, Cap x (g q).b 2 :=
  gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hq)

theorem weak_estimate (hd : Ball s u.t d) (hz : Ball s u.t z)
    (hp : First (u.P d) m)
    (hq : ∀ x, Cap x ((g (u.core z)).q - delta) (1/256000))
    (hb : GradCap (g (u.core z)).b (1/64000))
    (ht : ∀ a, H1 (dT chart a (g (u.core z)).q) ≤ m) (f : R) :
    W ((g (u.core z)).divP (momentum u d z)) ≤ 8748*m *
      (H1 (displacement d z) + M (reduce (g (u.core z)).b (momentum u d z) f) +
        W (grad chart f)) := by
  rw [metric_eq hd hz,W_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h := (W_sub _ _).trans (add_le_add (forcing_bound hp (displacement d z))
    (mean_bound hq hb ht (momentum u d z) f))
  refine (mul_le_mul_of_nonneg_left ((matrix_bound (inverse_cap hq) _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  have hn : 0 ≤ H1 (displacement d z) := add_nonneg (M_nonneg _) (G_nonneg _)
  linarith only [mul_nonneg hp.deriv.nonneg hn]

def rhs (P X B Y : Tensor R) := forcing P X + vectorSource B Y

theorem rhs_bound (hp : First P m) (hy : GradCap Y m) (X B : Tensor R) :
    W (rhs P X B Y) ≤ 81*m*(H1 X + M B) := by
  rw [mul_add]
  exact (W_add _ _).trans (add_le_add (forcing_bound hp X) (source_bound hy B))

theorem strong_estimate (hd : Ball s u.t d) (hz : Ball s u.t z)
    (hp : First (u.P d) m) (hy : GradCap (g (u.core z)).q m)
    (hb : ∀ x, Cap x (g (u.core z)).b 2) :
    W (divT chart (momentum u d z)) ≤ 729*m*(H1 (displacement d z) + M (momentum u d z)) := by
  rw [flat_eq hd hz,W_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left ((matrix_bound hb _).trans
    (mul_le_mul_of_nonneg_left (rhs_bound hp hy _ _) (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

variable {A' B' P' Y' : Tensor R}

theorem rhs_secant (hP : First (P'-P) n) (hY : GradCap (Y'-Y) n) (ht : GradCap Y' m)
    (X B B' : Tensor R) :
    W (rhs P' X B' Y' - rhs P X B Y) ≤ 81*n*(H1 X + M B) + 81*m*M (B'-B) := by
  have e : rhs P' X B' Y' - rhs P X B Y =
      rhs (P'-P) X B (Y'-Y) + vectorSource (B'-B) Y' := by
    simp only [rhs,forcing_sub,source_sub_right,source_sub_left]
    abel
  rw [e]
  exact (W_add _ _).trans (add_le_add (rhs_bound hP hY X B) (source_bound ht _))

theorem matrix_secant (hP : First (P'-P) n) (hY : GradCap (Y'-Y) n)
    (hA : ∀ x, Cap x (A'-A) n) (ha : ∀ x, Cap x A' 2) (ht : GradCap Y' m)
    (hp : First P 1) (hy : GradCap Y 1) (X B B' : Tensor R) :
    W ((1/2:ℝ) • applyVec A' (rhs P' X B' Y') - (1/2:ℝ) • applyVec A (rhs P X B Y)) ≤
      729*m*M (B'-B) + (2187/2)*n*(H1 X + M B) := by
  have e (a b : Vec R) :
      (1/2:ℝ) • applyVec A' a - (1/2:ℝ) • applyVec A b =
      (1/2:ℝ) • (applyVec A' (a-b) + applyVec (A'-A) b) := by
    rw [apply_sub,apply_sub_left,sub_add_sub_cancel,smul_sub]
  rw [e,W_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h₁ := (matrix_bound ha _).trans
    (mul_le_mul_of_nonneg_left (rhs_secant hP hY ht X B B') (by norm_num))
  have hn := hP.deriv.nonneg
  have h₂ := (matrix_bound hA _).trans
    (mul_le_mul_of_nonneg_left (rhs_bound hp hy X B) (by positivity))
  exact (mul_le_mul_of_nonneg_left ((W_add _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

#print axioms weak_estimate
#print axioms strong_estimate
#print axioms matrix_secant

end Div
end ADM.Quantum.Motion.Moving
