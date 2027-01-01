import TorusMovingRhoSecant

/-! # Metric, inverse and volume secants

The inverse difference is a product with the metric difference in
the middle. For the density we divide the determinant difference by
the sum of the volumes, which stays uniformly away from zero. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Finset
open scoped Topology
open TorusAtlas (Atlas Ball frame)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Rho

variable {s c : ℝ}

theorem metric (u : Atlas s c) (i j : I) : Sec s (fun d => (g (u.core d)).q i j) := by
  have hb (Y : Tensor R) : L (Y i j) ≤ H1 Y :=
    (L_tensor Y i j).trans (le_add_of_nonneg_right (G_nonneg _))
  refine ⟨joint_q u i j,(Est.fixed (s := s) (f := fun Y => Y i j) hb).congrOn
    (U := {d | Ball s u.t d}) u.near ?_⟩
  intro d hd z hz
  exact congrFun (congrFun (metric_sub (u := u) hd hz) i) j

theorem first (u : Atlas s c) (a i j : I) :
    Sec s (fun d => chart.d a ((g (u.core d)).q i j)) := by
  have hb (Y : Tensor R) : L (chart.d a (Y i j)) ≤ H1 Y :=
    ((L_tensor (dT chart a Y) i j).trans (M_d Y a)).trans (le_add_of_nonneg_left (M_nonneg _))
  refine ⟨(joint_q u i j).d a,(Est.fixed (s := s)
    (f := fun Y => chart.d a (Y i j)) hb).congrOn (U := {d | Ball s u.t d}) u.near ?_⟩
  intro d hd z hz
  dsimp only
  rw [← map_sub]
  exact congrArg (chart.d a) (congrFun (congrFun (metric_sub (u := u) hd hz) i) j)

theorem first_zero (u : Atlas s c) (a i j : I) :
    chart.d a ((g (u.core (center s))).q i j) = 0 := by
  rw [q_center]
  exact congrFun (congrFun (dT_delta (C := chart) a) i) j

private theorem inverse_sub (d z : Q) :
    (g d).b - (g z).b = -act (g d).b (act ((g d).q - (g z).q) (g z).b) := by
  rw [sub_act,(g z).reverse,act_sub,← act_assoc,(g d).inverse,delta_act,act_delta,neg_sub]

theorem inverse (u : Atlas s c) (i j : I) : Sec s (fun d => (g (u.core d)).b i j) := by
  refine ⟨joint_b u i j,?_⟩
  have e (d z : Input) : (g (u.core d)).b i j - (g (u.core z)).b i j =
      -(∑ k, (g (u.core d)).b i k * ∑ l, (g (u.core z)).b l j *
        ((g (u.core d)).q k l - (g (u.core z)).q k l)) := by
    have h := congrFun (congrFun (inverse_sub (u.core d) (u.core z)) i) j
    simp only [Pi.sub_apply,Pi.neg_apply,act] at h
    rw [h]
    congr 1
    exact sum_congr rfl fun k _ => congrArg (_ * ·) (sum_congr rfl fun l _ => mul_comm _ _)
  simp only [e]
  exact (Est.sum fun k => (Est.sum fun l => (metric u k l).est.mul
    (Coef.right (joint_b u l j))).mul (Coef.left (joint_b u i k))).neg

private theorem determinant (u : Atlas s c) : Sec s (fun d => det (g (u.core d)).q) := by
  have h := metric u
  unfold det
  exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
    ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))

private theorem volume_ne (d z : Q) (x : Point) : eval x ((g d).v + (g z).v) ≠ 0 := by
  rw [map_add]
  exact (add_pos (g_positive d x) (g_positive z x)).ne'

private def factor (d z : Q) := reciprocal _ (volume_ne d z)

private theorem volume_sub (d z : Q) :
    (g d).v - (g z).v = factor d z * (det (g d).q - det (g z).q) := by
  rw [← g_square,← g_square,factor]
  calc
    _ = ((g d).v - (g z).v) * (((g d).v + (g z).v) * reciprocal _ (volume_ne d z)) := by
      rw [mul_reciprocal,mul_one]
    _ = _ := by ring

private theorem inv_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |a⁻¹ - b⁻¹| ≤ |a-b| := by
  have h₁ := one_le_mul_of_one_le_of_one_le ha hb
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  rw [show a⁻¹ - b⁻¹ = (b-a)/(a*b) by field_simp,
    abs_div,abs_of_pos (mul_pos ha' hb'),abs_sub_comm b a]
  exact div_le_self (abs_nonneg _) h₁

private theorem factor_coef (u : Atlas s c) : Coef s (fun d z => factor (u.core d) (u.core z)) := by
  obtain ⟨K,hK,S,hS,hb⟩ := field_bounds (joint_v u)
  have hnear : ∀ᶠ d in 𝓝 (center s), ∀ x, 1/2 ≤ eval x (g (u.core d)).v := by
    filter_upwards [q_small u (by norm_num : (0:ℝ) < 1/12)] with d hd x
    have hv := (abs_le.mp (TorusStaticCurv.volume_bound (hd x) le_rfl)).1
    rw [map_sub,map_one] at hv
    linarith
  let U := {d | ∀ x, 1/2 ≤ eval x (g (u.core d)).v}
  have h : ∀ d ∈ U, ∀ z ∈ U, ∀ x, 1 ≤ eval x ((g (u.core d)).v + (g (u.core z)).v) := by
    intro d hd z hz x
    rw [map_add]
    linarith only [hd x,hz x]
  refine ⟨max 1 K,lt_max_of_lt_right hK,S ∩ U,inter_mem hS hnear,?_⟩
  intro d hd z hz
  dsimp only
  constructor
  · intro x
    have he := h d hd.2 z hz.2 x
    rw [factor,reciprocal_eval,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le he))]
    exact (inv_le_one_of_one_le₀ he).trans (le_max_left _ _)
  · intro d' hd' z' hz' x
    rw [map_sub,factor,factor,reciprocal_eval,reciprocal_eval]
    refine (inv_sub_le (h d hd.2 z hz.2 x) (h d' hd'.2 z' hz'.2 x)).trans ?_
    rw [← map_sub,add_sub_add_comm,map_add]
    refine (abs_add_le _ _).trans ((add_le_add ((hb d hd.1).2 d' hd'.1 x)
      ((hb z hz.1).2 z' hz'.1 x)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (step_nonneg _ _ _ _)

theorem volume (u : Atlas s c) : Sec s (fun d => (g (u.core d)).v) :=
  ⟨joint_v u,((determinant u).est.mul (factor_coef u)).congr fun d z =>
    volume_sub (u.core d) (u.core z)⟩

#print axioms metric
#print axioms first
#print axioms first_zero
#print axioms inverse
#print axioms volume
end Rho
end ADM.Quantum.Motion.Moving
