import TorusMotionBendBase

/-! # Exact metric secants for the kinetic form

The reciprocal of the sum of two positive volume fields is smooth and
periodic. Rationalizing their difference therefore works in the field
algebra itself, including on the diagonal. -/
noncomputable section
namespace ADM.Quantum.Motion.Bend
open Filter TorusSpace Wheeler
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusAtlas.Local (JointAt)
open TorusMetric (bend)
open TorusAtlas.Complementary (mid)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

variable {s c : ℝ} {u : Atlas s c} {d : Input}

private theorem det_secant (u : Atlas s c) :
    Secant s (fun d => det (g (u.core d)).q) := by
  have h := Secant.metric u
  unfold det
  exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
    ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))

private theorem volume_sum_ne (z z₀ : Q) (x : Point) :
    eval x ((g z).v + (g z₀).v) ≠ 0 := by
  rw [map_add]
  exact (add_pos (g_positive z x) (g_positive z₀ x)).ne'

private def volumeFactor (z z₀ : Q) :=
  -((g z).w * (g z₀).w) * reciprocal _ (volume_sum_ne z z₀)

private theorem w_sub (z z₀ : Q) :
    (g z).w - (g z₀).w = volumeFactor z z₀ * (det (g z).q - det (g z₀).q) := by
  rw [← g_square,← g_square,volumeFactor]
  calc
    _ = (g z).w * ((g z₀).v * (g z₀).w) - (g z₀).w * ((g z).v * (g z).w) := by
      rw [(g z).volume,(g z₀).volume,mul_one,mul_one]
    _ = -((g z).w * (g z₀).w) * ((g z).v - (g z₀).v) *
        (((g z).v + (g z₀).v) * reciprocal _ (volume_sum_ne z z₀)) := by
      rw [mul_reciprocal]
      ring
    _ = _ := by ring

private theorem w_secant (u : Atlas s c) :
    Secant s (fun d => (g (u.core d)).w) := by
  have hr : JointAt (center s) (fun d => reciprocal _ (volume_sum_ne (u.core d)
      (u.core (low d)))) := by
    intro x
    exact (((joint_v u).add (joint_v u).low) x).inv (volume_sum_ne _ _ x)
  have hv : JointAt (center s) (fun d => volumeFactor (u.core d) (u.core (low d))) :=
    ((joint_w u).mul (joint_w u).low).neg.mul hr
  refine ⟨joint_w u,?_⟩
  intro A ha hz
  refine ((det_secant u).weighted (ha.mul hv) (by simp [hz])).congr ?_
  exact Eventually.of_forall fun d => by rw [w_sub,mul_assoc]

/-- The coefficient of the (k,l) entry of the momentum in bend(i,j). -/
private def coeff (z : Q) (i j k l : I) :=
  let q := (g z).q
  (g z).w * (q i k * q j l + q i k * q j l - q i j * q k l)

private theorem coeff_secant (u : Atlas s c) (i j k l : I) :
    Secant s (fun d => coeff (u.core d) i j k l) := by
  have h := Secant.metric u
  have a := (h i k).mul (h j l)
  exact (w_secant u).mul ((a.add a).sub ((h i j).mul (h k l)))

private theorem bend_entry (z : Q) (P : Tensor R) (i j : I) :
    bend z P i j = ∑ k, ∑ l, P k l * coeff z i j k l := by
  simp only [bend,TorusMetric.normal,two_smul ℝ,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,
    both,pair,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold coeff
  ring

theorem bendDiff_factored (u : Atlas s c) {P : Input → Tensor R}
    (hp : ∀ i j, JointAt (center s) (fun d => P d i j)) (hz : P (center s) = 0) (i j : I) :
    Factored s (fun d => bendDiff (u.core d) (u.core (low d)) (P d) i j) := by
  simp only [bendDiff,Pi.sub_apply,bend_entry,← Finset.sum_sub_distrib,← mul_sub]
  exact Factored.sum fun k => Factored.sum fun l =>
    (coeff_secant u i j k l).weighted (hp k l) (by rw [hz]; rfl)

#print axioms bendDiff_factored

/-- On the homogeneous data the trace is spatially constant. Taking its
mean thus leaves the coefficient unchanged as a periodic field. -/
private theorem trace_eq (hd : Ball s u.t d) :
    (1/3:ℝ) • pair delta (bend (u.core (low d)) (u.P (low d))) =
      (2/3 * avg (kappa (u.core (low d)) (u.P (low d)) delta)) • (1:R) := by
  have h : ∀ k, chart.d k (pair delta (bend (u.core (low d)) (u.P (low d)))) = 0 := by
    intro k
    rw [pair_delta,diag,map_sum]
    exact Finset.sum_eq_zero fun i _ => low_bend_const hd i i k
  rw [LatticeShear.gradient_constant h,kappa_bend,two_mul,map_add,smul_smul]
  congr 1
  ring

private theorem trace_factored (u : Atlas s c) (i j : I) :
    Factored s (fun d => (2/3 * avg (kappa (u.core (low d)) (u.P (low d)) delta)) •
      waveQ d i j) := by
  have ht : JointAt (center s) (fun d => pair delta (bend (u.core d) (u.P d))) := by
    simp only [pair_delta,diag]
    exact joint_sum fun k => joint_bend u (P:=u.P) (joint_P u) k k
  have hz : (1/3:ℝ) • pair delta (bend (u.core (low (center s))) (u.P (low (center s)))) = 0 := by
    simp [low_center,P_center,bend,TorusMetric.normal,both,pair]
  refine (Factored.entry (ht.low.scale (1/3)) hz i j).congr ?_
  filter_upwards [u.near] with d hd
  rw [trace_eq hd,smul_mul_assoc,one_mul]

theorem test_factored (u : Atlas s c) (i j : I) :
    Factored s (fun d => waveTest u d i j) := by
  let P := fun d => mid (u.P d) (u.P (low d))
  have hp (k l : I) : JointAt (center s) (fun d => P d k l) :=
    ((joint_P u k l).add (joint_P u k l).low).scale (1/2)
  have hz : P (center s) = 0 := by simp [P,mid,low_center,P_center]
  exact (bendDiff_factored u (P:=P) hp hz i j).sub (trace_factored u i j)

theorem lowDiff_factored (u : Atlas s c) : Factored s (lowDiff u) := by
  have hp (i j : I) := bendDiff_factored u (P:=fun d => u.P (low d))
    (fun k l => (joint_P u k l).low) (P_center u) i j
  have ht : Factored s (fun d => pair (u.P (low d))
      (bendDiff (u.core d) (u.core (low d)) (u.P (low d)))) := by
    unfold pair
    exact Factored.sum fun i => Factored.sum fun j => (hp i j).mul (joint_P u i j).low
  refine (ht.mul (JointAt.one.scale (1/2))).congr ?_
  filter_upwards with d
  rw [pair_bendDiff,lowDiff]
  apply eval_ext
  intro x
  simp only [map_mul,map_smul,map_one,map_ofNat,smul_eq_mul]
  ring

#print axioms test_factored
#print axioms lowDiff_factored

end ADM.Quantum.Motion.Bend
