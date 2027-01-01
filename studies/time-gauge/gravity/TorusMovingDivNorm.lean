import TorusMovingDivMetric

/-! # Bilinear estimates with a derivative on only one factor -/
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

def GradCap (Y : Tensor R) (m : ℝ) := ∀ x k, Cap x (dT chart k Y) m

structure First (P : Tensor R) (m : ℝ) : Prop where
  value : ∀ x, Cap x P m
  deriv : GradCap P m

theorem GradCap.nonneg (h : GradCap Y m) : 0 ≤ m :=
  (abs_nonneg _).trans (h 0 0 0 0)

theorem GradCap.weaken (h : GradCap Y m) (e : m ≤ n) : GradCap Y n :=
  fun x k => (h x k).le e

theorem First.weaken (h : First P m) (e : m ≤ n) : First P n :=
  ⟨fun x => (h.value x).le e,h.deriv.weaken e⟩

theorem W_sub (v w : Vec R) : W (v-w) ≤ W v + W w := by
  have h := W_add v ((-1:ℝ) • w)
  have hn : (-1:ℝ) • w = -w := by
    funext i
    exact neg_one_smul ℝ (w i)
  rwa [W_smul,abs_neg,abs_one,one_mul,hn,← sub_eq_add_neg] at h

theorem matrix_bound (ha : ∀ x, Cap x A m) (v : Vec R) :
    W (applyVec A v) ≤ 9 * m * W v := by
  have hm := (abs_nonneg _).trans (ha 0 0 0)
  rw [show 9 * m * W v = 3*(3*(m*W v)) by ring]
  refine gauge_W_entries fun i => gauge_L_sum fun j => ?_
  exact (L_mul (f:=A i j) (fun x => ha x i j) _).trans
    (mul_le_mul_of_nonneg_left (L_vec v j) hm)

private theorem grad_position (hp : ∀ x, Cap x P m) (X : Tensor R) (a : I) :
    L (vectorSource P X a) ≤ 27 * m * G X := by
  have hm := (abs_nonneg _).trans (hp 0 0 0)
  have h₁ := (center_L _).trans ((gauge_pair_cap hp (dT chart a X)).trans
    (mul_le_mul_of_nonneg_left (M_d X a) (by positivity)))
  have h₂ : L (crossGrad P X a) ≤ 3*(3*(m*G X)) := by
    refine gauge_L_sum fun i => gauge_L_sum fun j => ?_
    exact (L_mul (f:=P i j) (fun x => hp x i j) _).trans
      (mul_le_mul_of_nonneg_left ((L_tensor (dT chart i X) a j).trans (M_d X i)) hm)
  refine (gauge_L_sub _ _).trans ?_
  rw [L_smul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h₁,h₂]

/-- Strong source bound, requiring no derivative of B. -/
theorem source_bound (hy : GradCap Y m) (B : Tensor R) :
    W (vectorSource B Y) ≤ 81 * m * M B := by
  rw [show 81*m*M B = 3*(27*m*M B) by ring]
  refine gauge_W_entries fun a => ?_
  have h₁ : L (LatticeExact.center (pair B (dT chart a Y))) ≤ 9*m*M B := by
    rw [pair_comm]
    exact (center_L _).trans (gauge_pair_cap (fun x => hy x a) B)
  have h₂ : L (crossGrad B Y a) ≤ 3*(3*(m*M B)) := by
    refine gauge_L_sum fun i => gauge_L_sum fun j => ?_
    rw [mul_comm]
    exact (L_mul (f:=chart.d i (Y a j)) (fun x => hy x i a j) _).trans
      (mul_le_mul_of_nonneg_left (L_tensor B i j) hy.nonneg)
  refine (gauge_L_sub _ _).trans ?_
  rw [L_smul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h₁,h₂]

theorem forcing_bound (hp : First P m) (X : Tensor R) :
    W (forcing P X) ≤ 81 * m * H1 X := by
  rw [show 81*m*H1 X = 3*(27*m*H1 X) by ring]
  refine gauge_W_entries fun a => ?_
  have h₂ : L (applyVec X (divT chart P) a) ≤ 3*(3*(m*M X)) := by
    unfold applyVec divT
    simp only [Finset.mul_sum]
    refine gauge_L_sum fun j => gauge_L_sum fun i => ?_
    rw [mul_comm]
    exact (L_mul (f:=chart.d i (P i j)) (fun x => hp.deriv x i i j) _).trans
      (mul_le_mul_of_nonneg_left (L_tensor X a j) hp.deriv.nonneg)
  rw [forcing,Pi.sub_apply,Pi.smul_apply]
  refine (gauge_L_sub _ _).trans ?_
  rw [L_smul,abs_of_pos (by norm_num : (0:ℝ)<2),H1]
  linarith only [grad_position hp.value X a,h₂,mul_nonneg hp.deriv.nonneg (M_nonneg X)]

theorem mean_bound {q : Q} (hq : ∀ x, Cap x ((g q).q-delta) (1/256000))
    (hb : GradCap (g q).b (1/64000))
    (ht : ∀ a, H1 (dT chart a (g q).q) ≤ m) (B : Tensor R) (f : R) :
    W (mean B (g q).q) ≤ 972 * m * (M (reduce (g q).b B f) + W (grad chart f)) := by
  rw [show 972*m*(M (reduce (g q).b B f) + W (grad chart f)) =
    3*(324*m*(M (reduce (g q).b B f) + W (grad chart f))) by ring]
  refine gauge_W_entries fun a => ?_
  rw [mean,L_smul,L_one,mul_one]
  exact (weak hq hb le_rfl B (dT chart a (g q).q) f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht a) (by norm_num))
      (add_nonneg (M_nonneg _) (W_nonneg _)))

#print axioms matrix_bound
#print axioms source_bound
#print axioms forcing_bound
#print axioms mean_bound

end Div
end ADM.Quantum.Motion.Moving
