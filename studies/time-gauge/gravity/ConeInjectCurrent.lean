import ConeInjectDefect

/-! # Smoothed charge and its two time derivatives

For the second derivative formula below the positions are held fixed at
the observed time and only the velocities move. This tests the terminal
velocity against a smoothed terminal position without requiring a velocity
bound in the completed space.
-/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

def wedge (z y a b : ℂ) := star z*b - star a*y

def row (h : ℝ) (f g a b : Field) (p : ℝ × ℝ) :=
  (cut h p.2:ℂ) * wedge (f p) (g p) (a p) (b p)

def total (h : ℝ) (f g a b : Field) (t : ℝ) :=
  ∫ x in -h⁻¹..h⁻¹, row h f g a b (t,x)

def Q (h : ℝ) (f g : Field) := total h (S h f) (S h g) (S h (dt f)) (S h (dt g))

def frozen (s : ℝ) (f : Field) (p : ℝ × ℝ) := f (s,p.2)

def test (h s : ℝ) (f : Field) :=
  total h (frozen s (S h f)) (frozen s (S h f)) (S h (dt f)) (S h (dt f))

theorem test_at (h s : ℝ) (f : Field) : test h s f s = Q h f f s := rfl

theorem row_cont {a b : Field} (h : ℝ) (hf : Continuous f) (hg : Continuous g)
    (ha : Continuous a) (hb : Continuous b) : Continuous (row h f g a b) :=
  (Complex.continuous_ofReal.comp ((cut_cont h).comp continuous_snd)).mul
    ((hf.star.mul hb).sub (ha.star.mul hg))

theorem frozen_cont (s : ℝ) (hf : Continuous f) : Continuous (frozen s f) :=
  hf.comp (continuous_const.prodMk continuous_snd)

private theorem star_d {a : ℝ → ℂ} {u : ℂ} {t : ℝ} (d : HasDerivAt a u t) :
    HasDerivAt (fun r => star (a r)) (star u) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t d

theorem wedge_d {z y a b : ℝ → ℂ} {z' y' a' b' : ℂ} {t : ℝ}
    (dz : HasDerivAt z z' t) (dy : HasDerivAt y y' t)
    (da : HasDerivAt a a' t) (db : HasDerivAt b b' t)
    (he : star z' * b t = star (a t) * y') :
    HasDerivAt (fun u => wedge (z u) (y u) (a u) (b u))
      (wedge (z t) (y t) a' b') t := by
  convert ((star_d dz).mul db).sub ((star_d da).mul dy) using 1
  rw [he, wedge]
  ring

theorem Q_deriv (h : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    HasDerivAt (Q h f g)
      (total h (S h f) (S h g) (S h (dt (dt f))) (S h (dt (dt g))) t) t := by
  apply param
    (row_cont h (S_cont h hf.continuous) (S_cont h hg.continuous)
      (S_cont h (dt_smooth hf).continuous) (S_cont h (dt_smooth hg).continuous))
    (row_cont h (S_cont h hf.continuous) (S_cont h hg.continuous)
      (S_cont h (dtt_cont hf)) (S_cont h (dtt_cont hg))) _ t (-h⁻¹) h⁻¹
  intro u x
  exact (wedge_d (S_dt h hf.continuous (dt_smooth hf).continuous (has_dt hf) u x)
    (S_dt h hg.continuous (dt_smooth hg).continuous (has_dt hg) u x)
    (S_dt h (dt_smooth hf).continuous (dtt_cont hf) (has_dtt hf) u x)
    (S_dt h (dt_smooth hg).continuous (dtt_cont hg) (has_dtt hg) u x) rfl).const_mul (cut h x:ℂ)

theorem test_deriv (h s : ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (test h s f)
      (total h (frozen s (S h f)) (frozen s (S h f))
        (S h (dt (dt f))) (S h (dt (dt f))) t) t := by
  have hc := frozen_cont s (S_cont h hf.continuous)
  have ha := S_cont h (dt_smooth hf).continuous
  have hb := S_cont h (dtt_cont hf)
  apply param (row_cont h hc hc ha ha) (row_cont h hc hc hb hb) _ t (-h⁻¹) h⁻¹
  intro u x
  have d := S_dt h (dt_smooth hf).continuous (dtt_cont hf) (has_dtt hf) u x
  have e := hasDerivAt_const u (S h f (s,x))
  exact (wedge_d e e d d (by simp)).const_mul (cut h x:ℂ)

theorem wedge_space (h : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t x : ℝ) :
    HasDerivAt (fun y => wedge (S h f (t,y)) (S h g (t,y))
      (S h (dx f) (t,y)) (S h (dx g) (t,y)))
      (wedge (S h f (t,x)) (S h g (t,x))
        (S h (dx (dx f)) (t,x)) (S h (dx (dx g)) (t,x))) x :=
  wedge_d (S_dx h hf.continuous (dx_smooth hf).continuous (has_dx hf) t x)
    (S_dx h hg.continuous (dx_smooth hg).continuous (has_dx hg) t x)
    (S_dx h (dx_smooth hf).continuous (dxx_cont hf) (has_dxx hf) t x)
    (S_dx h (dx_smooth hg).continuous (dxx_cont hg) (has_dxx hg) t x) rfl

#print axioms Q_deriv
#print axioms test_deriv
#print axioms wedge_space
end ADM.Cone.KG.Observe.Smooth
