import TorusQuadraticBernsteinBase

/-! # Exact scalar Bernstein moments and a uniform second-moment estimate -/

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

private def constant (y : ℝ) : End := (y:ℂ) • (1:End)

private theorem constant_sa (y : ℝ) : IsSelfAdjoint (constant y) := by
  unfold IsSelfAdjoint constant
  rw [star_smul]
  erw [star_one End]
  rw [Complex.star_def,Complex.conj_ofReal]

private theorem constant_apply (y : ℝ) (x : ↥neutral) : constant y x = (y:ℂ) • x := by
  rw [constant,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]

private theorem power_apply {L : End} {r : ℝ}
    (hL : ∀ x : ↥neutral, L x = (r:ℂ) • x) (m : ℕ) (x : ↥neutral) :
    (L^m) x = ((r^m:ℝ):ℂ) • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,hL,ih,smul_smul,pow_succ',Complex.ofReal_mul]

private theorem constant_weight (n : ℕ) (y : ℝ) (k : Fin (n+1)) (x : ↥neutral) :
    W (constant y) n k x = (weight n y k : ℂ) • x := by
  have hy (u : ↥neutral) : Sample.yes (constant y) u = (((1+y)/2:ℝ):ℂ) • u := by
    rw [Sample.yes,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,constant_apply,show (1+y)/2 = (1/2)*(1+y) by ring,
      Complex.ofReal_mul,← smul_smul,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
  have hn (u : ↥neutral) : Sample.no (constant y) u = (((1-y)/2:ℝ):ℂ) • u := by
    rw [Sample.no,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,constant_apply,show (1-y)/2 = (1/2)*(1-y) by ring,
      Complex.ofReal_mul,← smul_smul,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  rw [W,Sample.measurement,Sample.effect,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,power_apply hy,power_apply hn,smul_smul,
    weight,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← smul_smul (n.choose k.val : ℂ),Nat.cast_smul_eq_nsmul,Complex.ofReal_mul]

private theorem scalar_prob (n : ℕ) (y : ℝ) (k : Fin (n+1)) :
    Sample.prob (constant y) n vacuum k = weight n y k := by
  change (⟪vacuum,W (constant y) n k vacuum⟫_ℂ).re = _
  rw [constant_weight,inner_smul_right,inner_self_eq_norm_sq_to_K,vacuum_unit,
    RCLike.ofReal_one,one_pow,mul_one,Complex.ofReal_re]

theorem weight_sum (n : ℕ) (y : ℝ) : ∑ k, weight n y k = 1 := by
  simp_rw [← scalar_prob]
  rw [Sample.prob_sum,vacuum_unit,one_pow]

theorem mean (hn : 0 < n) (y : ℝ) : ∑ k, node n k * weight n y k = y := by
  simp_rw [← scalar_prob,node]
  rw [Sample.raw_mean _ hn,constant,Sample.ev_real,Sample.ev_one,vacuum_unit,one_pow,mul_one]

theorem variance (hn : 0 < n) (y : ℝ) :
    ∑ k, (node n k-y)^2 * weight n y k = (1-y^2)/n := by
  simp_rw [← scalar_prob,node]
  rw [← Sample.loss,Sample.loss_eq (constant_sa y) hn,constant_apply,sub_self,norm_zero,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,vacuum_unit,mul_one,sq_abs,one_pow]
  ring

theorem weighted_error {d : Fin (n+1) → ℝ} (hy : |y| ≤ 1) (hn : 0 < n) (hC : 0 ≤ C)
    (h : ∀ k, d k ≤ ε + C*(node n k-y)^2) :
    ∑ k, weight n y k * d k ≤ ε + C/n := by
  have hh (k : Fin (n+1)) :
      weight n y k * d k ≤ weight n y k * ε + C*((node n k-y)^2 * weight n y k) :=
    (mul_le_mul_of_nonneg_left (h k) (weight_nonneg hy n k)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun k _ => hh k).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,weight_sum,one_mul,variance hn]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hC (sub_le_self _ (sq_nonneg _))) (Nat.cast_nonneg _)

#print axioms weight_sum
#print axioms mean
#print axioms variance
#print axioms weighted_error

end ADM.Quantum.Osgood.Quadratic.Bernstein
