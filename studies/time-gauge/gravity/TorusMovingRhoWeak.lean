import TorusMovingRhoPrincipal

/-! # One spatial integration by parts for arbitrary tests

The derivative falling on the frozen coefficient is uniformly small.
This keeps an arbitrarily small coefficient on the undifferentiated
test, even when that test has nonzero mean. -/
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

open TorusLapse (cap_mul cap_sum)
variable {s c ε : ℝ} {y : Q}

private theorem symbol_cap (hc : Curvature.Close y) (i j k l : I) (x : Point) :
    |eval x (symbol y i j k l)| ≤ 8 := by
  have e : symbol y i j k l = (g y).dens i k * (g y).b j l - (g y).dens i j * (g y).b k l := by
    simp only [symbol,Metric.dens,Pi.smul_apply,smul_eq_mul,mul_sub,mul_assoc]
  rw [e,map_sub,map_mul,map_mul]
  exact (abs_sub _ _).trans ((add_le_add (cap_mul (hc.dens x i k) (hc.inv x j l))
    (cap_mul (hc.dens x i j) (hc.inv x k l))).trans (by norm_num))

private theorem d_symbol_zero (u : Atlas s c) (i j k l : I) :
    chart.d i (symbol (u.core (center s)) i j k l) = 0 := by
  have hv := (g (u.core (center s))).parallel i
  simp only [connection_zero,sum_const_zero,mul_zero] at hv
  simp only [symbol,Derivation.leibniz,smul_eq_mul,map_sub,hv,db_zero,mul_zero,
    add_zero,sub_zero]

private theorem test_entry (hε : 0 < ε) {A : R} {i : I}
    (ha : ∀ x, |eval x A| ≤ 8) (hd : ∀ x, |eval x (chart.d i A)| ≤ ε)
    (j k l : I) (f : R) (Y : Tensor R) :
    |avg (f * (A * chart.d i (chart.d j (Y k l))))| ≤
      (ε * L f + 8 * W (grad chart f)) * H1 Y := by
  rw [← mul_assoc,LatticeGauge.parts,abs_neg]
  refine (L_cs _ _).trans (mul_le_mul ?_ ?_ (L_nonneg _)
    (add_nonneg (mul_nonneg hε.le (L_nonneg _)) (mul_nonneg (by norm_num) (W_nonneg _))))
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f]
    exact (L_add _ _).trans (add_le_add (L_mul hd f)
      ((L_mul ha _).trans (mul_le_mul_of_nonneg_left (L_d f i) (by norm_num))))
  · exact ((L_tensor (dT chart j Y) k l).trans (M_d Y j)).trans
      (le_add_of_nonneg_left (M_nonneg _))

private theorem test_frozen (hc : Curvature.Close y) (hε : 0 < ε)
    (hd : ∀ i j k l x, |eval x (chart.d i (symbol y i j k l))| ≤ ε / 162)
    (f : R) (Y : Tensor R) :
    |avg (f * ((g y).v * LinearRic (g y).b Y))| ≤
      (ε/2 * L f + 648 * W (grad chart f)) * H1 Y := by
  simp only [symbol_expansion,mul_sum,map_sum]
  have he := cap_sum fun i => cap_sum fun j => cap_sum fun k => cap_sum fun l =>
    test_entry (by positivity : 0 < ε / 162) (symbol_cap hc i j k l) (hd i j k l) j k l f Y
  exact he.trans_eq (by ring)

/-- Both the principal remainder and the coefficient of the zeroth-order
test norm tend to zero. The gradient coefficient is absolute. -/
theorem tested (u : Atlas s c) (hε : 0 < ε) :
    ∃ S ∈ 𝓝 (center s), ∀ d ∈ S, ∀ z ∈ S,
      L (err u d z) ≤ ε * H1 (X d z) ∧
      ∀ f : R, |avg (f * (rho (u.core d) - rho (u.core z)))| ≤
        (ε * L f + 648 * W (grad chart f)) * H1 (X d z) := by
  obtain ⟨T,hT,hE⟩ := err_small u (ε/2) (by positivity)
  have hD := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => eventually_all.mpr fun l =>
      field_small ((symbol_sec u i j k l).joint.d i) (d_symbol_zero u i j k l)
        (by positivity : 0 < ε / 162)
  have hC : ∀ᶠ z in 𝓝 (center s), Curvature.Close (u.core z) :=
    q_small u (by norm_num : (0:ℝ) < 1/256000)
  refine ⟨_,inter_mem hT (hC.and hD),?_⟩
  intro d hd z hz
  have he := hE d hd.1 z hz.1
  refine ⟨he.trans (mul_le_mul_of_nonneg_right (by linarith) (h1 _)),?_⟩
  intro f
  have hf := test_frozen hz.2.1 hε hz.2.2 f (X d z)
  have hr := (L_cs f (err u d z)).trans (mul_le_mul_of_nonneg_left he (L_nonneg f))
  rw [show rho (u.core d) - rho (u.core z) = err u d z + frozen u d z from
    (sub_add_cancel _ _).symm,mul_add,map_add]
  exact (abs_add_le _ _).trans ((add_le_add hr hf).trans_eq (by ring))

theorem W_grad_one : W (grad chart 1) = 0 := by
  simp [W,dot,grad]

#print axioms tested
#print axioms W_grad_one
end Rho
end ADM.Quantum.Motion.Moving
