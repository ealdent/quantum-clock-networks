import TorusOrbitEnergyStaticSize

/-! # Recentering the kinetic and curvature weights and bounding curvature by positivity -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}
variable {E W : ℝ}

def curvatureAt (S : StaticScaling u a e) (r : ℝ) (x : Coord) :=
  exp (r-s) * S.scaling.choose x

theorem static_rescale (S : StaticScaling u a e) (hr : |r-s| ≤ a) (ht : |r+t-s| ≤ a)
    (x p : Coord) :
    staticHessian u e (r+t) x p =
      exp (-t) * staticHessian u e r x (exp (-t) • p) +
        (exp t - exp (-t)) * curvatureAt S r x := by
  have h := S.scaling.choose_spec
  rw [h _ ht,h _ hr x,curvatureAt,smul_smul,← Real.exp_add,
    show s-(r+t) = s-r + -t by ring,
    show r+t-s = r-s+t by ring,Real.exp_add,Real.exp_add (r-s)]
  ring

theorem static_positivity (S : StaticScaling u a e) (h : StaticBounds u a e L)
    (hr : |r-s| ≤ a) (ht : |r+t-s| ≤ a) (x p : Coord) :
    0 ≤ exp (-t) * staticHessian u e r x p +
        (exp t - exp (-t)) * curvatureAt S r x := by
  have hp := h.nonneg ht x (exp t • p)
  rw [static_rescale S hr ht,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] at hp
  exact hp

def scalePrice (a : ℝ) := exp (a/2) / (exp (a/2) - exp (-(a/2)))

theorem scale_den (ha : 0 < a) : 0 < exp (a/2) - exp (-(a/2)) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem scalePrice_pos (ha : 0 < a) : 0 < scalePrice a :=
  div_pos (Real.exp_pos _) (scale_den ha)

theorem static_curvature_le (M : Margin u a e) (S : StaticScaling u a e)
    (h : StaticBounds u a e L) (hr : |r-s| ≤ a/2) (x p : Coord) :
    |curvatureAt S r x| ≤ scalePrice a * staticHessian u e r x p := by
  have ha := M.pos
  have hr' : |r-s| ≤ a := by linarith
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  have h₁ := static_positivity S h hr' (t:=a/2) (by rw [abs_le]; constructor <;> linarith) x p
  have h₂ := static_positivity S h hr' (t:=-(a/2)) (by rw [abs_le]; constructor <;> linarith) x p
  rw [neg_neg] at h₂
  have h₃ := mul_nonneg (scale_den ha).le (h.nonneg hr' x p)
  rw [scalePrice,div_mul_eq_mul_div,le_div_iff₀ (scale_den ha),← abs_of_pos (scale_den ha),
    ← abs_mul,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃]

#print axioms static_rescale
#print axioms static_positivity
#print axioms static_curvature_le
end ADM.Quantum.Osgood
