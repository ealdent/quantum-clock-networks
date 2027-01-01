import TorusMovingBendFactor

/-! # Rationalized volume change in the moving mixed test -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c} {d z : Input}

namespace Factor
open TorusMetric (bend)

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
  have hr : Joint s (fun p => reciprocal _ (volume_sum_ne (u.core p.1) (u.core p.2))) := by
    intro x
    exact (((Joint.left (joint_v u)).add (Joint.right (joint_v u))) x).inv (volume_sum_ne _ _ x)
  have hv : Joint s (fun p => volumeFactor (u.core p.1) (u.core p.2)) :=
    ((Joint.left (joint_w u)).mul (Joint.right (joint_w u))).neg.mul hr
  refine ⟨joint_w u,?_⟩
  intro A ha hz
  refine ((det_secant u).weighted (ha.mul hv) (by simp [hz])).congr ?_
  exact Eventually.of_forall fun p => by rw [w_sub,mul_assoc]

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

theorem bend_factored (u : Atlas s c) {P : Duo → Tensor R}
    (hp : ∀ i j, Joint s (fun p => P p i j)) (hz : P (diagonal s) = 0) (i j : I) :
    Factored s (fun p => bendDiff (u.core p.1) (u.core p.2) (P p) i j) := by
  simp only [bendDiff,Pi.sub_apply,bend_entry,← Finset.sum_sub_distrib,← mul_sub]
  exact Factored.sum fun k => Factored.sum fun l =>
    (coeff_secant u i j k l).weighted (hp k l) (by rw [hz]; rfl)

theorem mixed_factored (b : Gauge u) (i j : I) :
    Factored s (fun p => mixed b p.1 p.2 i j) := by
  let P := fun p : Duo => mid (u.P p.1) (u.P p.2)
  have hp (k l : I) : Joint s (fun p => P p k l) :=
    ((Joint.left (joint_P u k l)).add (Joint.right (joint_P u k l))).scale (1/2)
  have hz : P (diagonal s) = 0 := by simp [P,mid,diagonal,P_center]
  exact ((bend_factored u (P:=P) hp hz i j).mul (Joint.right (joint_mass b))).sub
    (Factored.entry (Joint.right (joint_sigma b)) (sigma_center b) i j)

#print axioms bend_factored
#print axioms mixed_factored
end Factor
end ADM.Quantum.Motion.Moving
