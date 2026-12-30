import YamabeCurve

/-! The first variation of the actual scalar-curvature density along
the positive conformal-factor path. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open ShapeTime
open Half (Positive)
open Filter
open scoped Topology


variable {u : R} {t : ℝ}

theorem segment_jets (u : R) (t : ℝ) :
    JetVariation (fun s => ShapeTime.segment u (t+s)) (u-1) := by
  apply (JetVariation.line (ShapeTime.segment u t) (u-1)).congr
  filter_upwards with s
  rw [ShapeTime.segment,ShapeTime.segment,_root_.add_smul,add_assoc]

theorem fourth_jets (u : R) (t : ℝ) (a : R) :
    JetVariation (fun s => ShapeTime.segment u (t+s) ^ 4 * a) (4*(u-1)*ShapeTime.segment u t ^ 3*a) := by
  have h := segment_jets u t
  have e := (((h.mul h).mul h).mul h).mul (JetVariation.const a)
  simp only [add_zero,mul_zero] at e
  convert e using 1
  · funext s
    ring
  · ring

theorem path_jets (z : Q) (hp : Positive (ShapeTime.segment u t)) (j : J) :
    JetVariation (fun s => (path z u (t+s)).val j)
      (project region.flip (scale (path z u t) (2*factor u t)) j) := by
  have p := (segment_jets u t).base.positive (by rw [add_zero]; exact hp)
  rw [scale_project]
  rcases j with _ | ⟨i,j⟩
  · apply (JetVariation.const (phi z)).congr
    filter_upwards [p] with s hs
    rw [path_eq z hs]
    rfl
  change JetVariation _ (2 * factor u t * (g (path z u t)).q i j)
  rw [path_q z hp]
  have e (a : R) : 2 * factor u t * (ShapeTime.segment u t ^ 4 * a) = 4 * (u-1) * ShapeTime.segment u t ^ 3 * a := by
    calc
      _ = 2 * (ShapeTime.segment u t * factor u t) * ShapeTime.segment u t ^ 3 * a := by ring
      _ = _ := by rw [factor_mul hp]; ring
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,e]
  apply (fourth_jets u t ((g z).q i j)).congr
  filter_upwards [p] with s hs
  rw [path_eq z hs]
  rfl

private theorem shift_deriv {F : ℝ → ℝ} {d : ℝ} (h : HasDerivAt (fun s => F (t+s)) d 0) :
    HasDerivAt F d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,add_zero] using h

theorem path_derivative (z : Q) (hp : Positive (ShapeTime.segment u t)) (x : Point) :
    HasDerivAt (fun s => eval x (K (path z u s)))
      (eval x (factor u t) * eval x (K (path z u t)) - 8 * eval x (lap z u)) t := by
  have he := Density.variation (F:=fun s => (path z u (t+s)).val)
    (v:=project region.flip (scale (path z u t) (2 * factor u t))) (path_jets z hp)
    (fun s => region.valid_expr Conformal.curvature (path z u (t+s)))
  simp only [add_zero,Region.expr_eval,Conformal.curvature_read,← Density.tangent_eq] at he
  have d := he.base.pointwise x
  change HasDerivAt (fun s => eval x (K (path z u (t+s))))
    (eval x (region.velocity (path z u t) Conformal.curvature
      (scale (path z u t) (2 * factor u t)))) 0 at d
  rw [conformal_delta,path_lap z hp,map_sub,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,
    show (4:ℝ) * (2 * eval x (lap z u)) = 8 * eval x (lap z u) by ring] at d
  exact shift_deriv d

#print axioms path_jets
#print axioms path_derivative
end ADM.Quantum.Yamabe
