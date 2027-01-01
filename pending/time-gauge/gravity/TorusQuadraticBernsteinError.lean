import TorusQuadraticBernsteinBase

/-! # Passing approximate eigenvectors through a fixed Bernstein partition -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Bernstein
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Pair
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {T P : End} {n : ℕ} {y : ℝ}

private theorem product_error {L R : End} {p q a b : ℝ} {x : ↥neutral}
    (hL : ∀ u : ↥neutral, ‖L u‖ ≤ ‖u‖) (hq : |q| ≤ 1)
    (h₁ : ‖L x - (p:ℂ) • x‖ ≤ a) (h₂ : ‖R x - (q:ℂ) • x‖ ≤ b) :
    ‖(L*R) x - ((p*q:ℝ):ℂ) • x‖ ≤ a+b := by
  have h : (L*R) x - ((p*q:ℝ):ℂ) • x =
      (q:ℂ) • (L x - (p:ℂ) • x) + L (R x - (q:ℂ) • x) := by
    rw [ContinuousLinearMap.mul_apply,map_sub,map_smul,smul_sub,smul_smul,
      Complex.ofReal_mul,mul_comm (q:ℂ)]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((hL _).trans h₂))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans h₁

private theorem power_error {L : End} {p : ℝ} {x : ↥neutral}
    (hL : ∀ u : ↥neutral, ‖L u‖ ≤ ‖u‖) (hp : |p| ≤ 1)
    (h₁ : ‖L x - (p:ℂ) • x‖ ≤ ε) (m : ℕ) :
    ‖(L^m) x - ((p^m:ℝ):ℂ) • x‖ ≤ m * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*ε)]
    exact product_error hL (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hp) h₁ ih

private theorem power_contract {L : End} (hL : ∀ u : ↥neutral, ‖L u‖ ≤ ‖u‖) (m : ℕ)
    (u : ↥neutral) : ‖(L^m) u‖ ≤ ‖u‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact (hL _).trans ih

private theorem yes_contract (hc : ‖T‖ ≤ 1) (u : ↥neutral) : ‖Sample.yes T u‖ ≤ ‖u‖ := by
  rw [Sample.yes,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith only [norm_add_le u (T u),T.le_of_opNorm_le hc u]

private theorem no_contract (hc : ‖T‖ ≤ 1) (u : ↥neutral) : ‖Sample.no T u‖ ≤ ‖u‖ := by
  rw [Sample.no,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith only [norm_sub_le u (T u),T.le_of_opNorm_le hc u]

private theorem halves (T : End) (x : ↥neutral) (y : ℝ) :
    ‖Sample.yes T x - (((1+y)/2:ℝ):ℂ) • x‖ ≤ ‖T x - (y:ℂ) • x‖ ∧
    ‖Sample.no T x - (((1-y)/2:ℝ):ℂ) • x‖ ≤ ‖T x - (y:ℂ) • x‖ := by
  have hl : ‖((1/2:ℝ):ℂ) • (T x - (y:ℂ) • x)‖ ≤ ‖T x - (y:ℂ) • x‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have h1 : Sample.yes T x - (((1+y)/2:ℝ):ℂ) • x =
      ((1/2:ℝ):ℂ) • (T x - (y:ℂ) • x) := by
    rw [Sample.yes,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,show (1+y)/2 = (1/2)*(1+y) by ring,Complex.ofReal_mul,
      ← smul_smul,← smul_sub,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
    congr 1
    abel
  have h2 : Sample.no T x - (((1-y)/2:ℝ):ℂ) • x =
      -(((1/2:ℝ):ℂ) • (T x - (y:ℂ) • x)) := by
    rw [Sample.no,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,show (1-y)/2 = (1/2)*(1-y) by ring,Complex.ofReal_mul,
      ← smul_smul,← smul_sub,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,← smul_neg]
    congr 1
    abel
  rw [h1,h2,norm_neg]
  exact ⟨hl,hl⟩

theorem W_error (hc : ‖T‖ ≤ 1) (hy : |y| ≤ 1) (n : ℕ) (k : Fin (n+1)) (x : ↥neutral) :
    ‖W T n k x - (weight n y k : ℂ) • x‖ ≤
      ((n.choose k.val:ℝ)*n) * ‖T x - (y:ℂ) • x‖ := by
  have h₁ : |(1+y)/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hy]
  have h₂ : |(1-y)/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hy]
  have hq : |((1-y)/2)^(n-k.val)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h₂
  have h := product_error (power_contract (yes_contract hc) k.val) hq
    (power_error (yes_contract hc) h₁ (halves T x y).1 k.val)
    (power_error (no_contract hc) h₂ (halves T x y).2 (n-k.val))
  rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] at h
  rw [W,Sample.measurement,Sample.effect,ContinuousLinearMap.smul_apply,weight,
    nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast,← smul_smul,
    Nat.cast_smul_eq_nsmul,← smul_sub,mul_assoc]
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

def cost (n : ℕ) : ℝ := ∑ k : Fin (n+1), ((n.choose k.val:ℝ)*n)

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := Finset.sum_nonneg fun _ _ => by positivity

theorem blend_error {P : Fin (n+1) → End} (hc : ‖T‖ ≤ 1)
    (hp : ∀ k, ‖P k‖ ≤ 1) (hcomm : ∀ k, Commute (P k) T) (hy : |y| ≤ 1)
    (x : ↥neutral) :
    ‖blend T n P x - ∑ k, (weight n y k : ℂ) • P k x‖ ≤
      cost n * ‖T x - (y:ℂ) • x‖ := by
  rw [blend,ContinuousLinearMap.sum_apply,← Finset.sum_sub_distrib,cost,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← (W_commute (hcomm k) n k).eq,ContinuousLinearMap.mul_apply,← map_smul,← map_sub]
  exact ((P k).le_of_opNorm_le (hp k) _).trans (by rw [one_mul]; exact W_error hc hy n k x)

#print axioms W_error
#print axioms blend_error

end ADM.Quantum.Osgood.Quadratic.Bernstein
