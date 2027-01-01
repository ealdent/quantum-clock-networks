import GravInsertionGuard

/-! # One polynomial sequence for the full joint multiplication graph -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

/-- Equality in the iterated Hilbert space, with the null sets allowed to
depend on the polynomial. No jointly measurable representatives are needed. -/
def Multiplies (x : Space) (p : Bivariate) (y : Space) : Prop :=
  ∀ᵐ t : ℝ ∂μ, ∀ᵐ w : ℝ ∂μ, y t w = x t w * (p.eval (C (w:ℂ))).eval (t:ℂ)

def Diagonal (V : Bivariate → Space) := ∀ p, Multiplies (V 1) p (V p)

private theorem compare_products {x y z : Space} {p r : Bivariate} {K : ℝ}
    (h : Multiplies x p y) (j : Multiplies x r z) (b : Bivariate)
    (e : ∀ t w : ℝ, 0 < t → 0 < w →
      ‖(p.eval (C (w:ℂ))).eval (t:ℂ)‖ ≤ K * ‖(r.eval (C (w:ℂ))).eval (t:ℂ)‖) :
    ‖J (b*p) - y‖ ≤ K * ‖J (b*r) - z‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (J (b*p)) y,Lp.coeFn_sub (J (b*r)) z,
    J_eval (b*p),J_eval (b*r),h,j,law_pos] with t a d f g m n ht
  rw [a,d,Pi.sub_apply,Pi.sub_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (J (b*p) t) (y t),Lp.coeFn_sub (J (b*r) t) (z t),
    f,g,m,n,law_pos] with w c i j k s u hw
  rw [c,i,Pi.sub_apply,Pi.sub_apply,j,k,s,u,eval_mul,eval_mul,eval_mul,eval_mul,
    ← sub_mul,← sub_mul,norm_mul,norm_mul,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (e t w ht hw) (norm_nonneg _)

def Dominated (m n : ℕ → ℕ) (p : Bivariate) : Prop :=
  ∃ K : ℝ, ∀ᶠ i in atTop, ∀ t w : ℝ, 0 < t → 0 < w →
    ‖(p.eval (C (w:ℂ))).eval (t:ℂ)‖ ≤ K * ((1+t)^(m i)*(1+w)^(n i))

theorem synchronized (x : Space) (m n : ℕ → ℕ)
    (hx : ∀ i, ∃ y, Multiplies x (guardPoly (m i) (n i)) y) :
    ∃ b : ℕ → Bivariate, ∀ p y, Multiplies x p y → Dominated m n p →
      Tendsto (fun i => J (b i * p)) atTop (𝓝 y) := by
  choose d hd using hx
  have h (i : ℕ) : ∃ b : Bivariate, ‖J (b * guardPoly (m i) (n i)) - d i‖ < 1/((i:ℝ)+1) := by
    obtain ⟨_,⟨b,rfl⟩,e⟩ := Metric.mem_closure_iff.mp (guard_dense (m i) (n i) (d i))
      (1/((i:ℝ)+1)) (by positivity)
    rw [dist_comm,dist_eq_norm] at e
    exact ⟨b,by rw [mul_comm b]; exact e⟩
  choose b hb using h
  refine ⟨b,fun p y hy hp => ?_⟩
  obtain ⟨K,hK⟩ := hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun i => ‖J (b i * guardPoly (m i) (n i)) - d i‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun i => (hb i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' := ht.const_mul K
  rw [mul_zero] at ht'
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
  filter_upwards [hK] with i hi
  apply compare_products hy (hd i)
  intro t w ht hw
  rw [guard_eval,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact hi t w ht hw

private theorem bounded_monomial (i : ℕ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : i ≤ n) :
    ‖(t:ℂ)^i‖ ≤ (1+t)^n := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  exact (pow_le_pow_left₀ ht.le (show t ≤ 1+t by linarith) i).trans
    (pow_le_pow_right₀ (show 1 ≤ 1+t by linarith) hn)

private theorem scalar_bound (q : ℂ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i : ℕ in atTop, ∀ t : ℝ, 0 < t →
      ‖q.eval (t:ℂ)‖ ≤ K * (1+t)^i := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨K,a,ha⟩ := hf
    obtain ⟨L,b,hb⟩ := hg
    refine ⟨K+L,add_nonneg a b,?_⟩
    filter_upwards [ha,hb] with n u v
    intro t ht
    rw [eval_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (u t ht) (v t ht))
  | monomial n c =>
    refine ⟨‖c‖,norm_nonneg _,?_⟩
    filter_upwards [eventually_ge_atTop n] with i hi
    intro t ht
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_pow,eval_X,eval_C,norm_mul]
    exact mul_le_mul_of_nonneg_left (bounded_monomial n ht hi) (norm_nonneg _)

theorem dominated_joint (p : Bivariate) : Dominated id id p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨K,ha⟩ := hf
    obtain ⟨L,hb⟩ := hg
    refine ⟨K+L,?_⟩
    filter_upwards [ha,hb] with n u v
    intro t w ht hw
    rw [eval_add,eval_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (u t w ht hw) (v t w ht hw))
  | monomial n q =>
    obtain ⟨K,hK,hq⟩ := scalar_bound q
    refine ⟨K,?_⟩
    filter_upwards [hq,eventually_ge_atTop n] with i h hi
    intro t w ht hw
    rw [at_monomial,eval_smul,smul_eq_mul,norm_mul,← mul_assoc,mul_comm]
    exact mul_le_mul (h t ht) (bounded_monomial n hw hi) (norm_nonneg _) (by positivity)

theorem dominated_theta (n : ℕ) : Dominated (fun _ => 0) id (X^n) := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  intro t w _ hw
  rw [eval_pow,eval_X,eval_pow,eval_C,pow_zero,one_mul,one_mul]
  exact bounded_monomial n hw hi

theorem Diagonal.approximate {V : Bivariate → Space} (h : Diagonal V) :
    ∃ b : ℕ → Bivariate, ∀ p, Tendsto (fun i => J (b i * p)) atTop (𝓝 (V p)) := by
  obtain ⟨b,hb⟩ := synchronized (V 1) id id (fun _ => ⟨_,h _⟩)
  exact ⟨b,fun p => hb p _ (h p) (dominated_joint p)⟩

#print axioms synchronized
#print axioms dominated_joint
#print axioms Diagonal.approximate
end ADM.Quantum.GravJoint.Local
