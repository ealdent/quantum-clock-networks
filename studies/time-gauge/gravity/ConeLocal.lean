import ConeFields

/-! # Pointwise sesquilinear conservation law -/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 640000

def density (f g : Field) (p : ℝ × ℝ) :=
  star (f p) * dt g p - star (dt f p) * g p

/-- The outward spatial flux has the opposite sign, so the local
identity here is ∂ₜ density = ∂ₓ flux. -/
def flux (v : ℝ) (f g : Field) (p : ℝ × ℝ) :=
  (v:ℂ)^2 * (star (f p) * dx g p - star (dx f p) * g p)

def source (v : ℝ) (f g : Field) (p : ℝ × ℝ) :=
  (v:ℂ)^2 * (star (f p) * dx (dx g) p - star (dx (dx f) p) * g p)

def charge (f g : Field) (t : ℝ) := ∫ x, density f g (t,x)

private theorem has_star {a : ℝ → ℂ} {a' : ℂ} {t : ℝ} (h : HasDerivAt a a' t) :
    HasDerivAt (fun s => star (a s)) (star a') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

private theorem wronskian {a b a' b' : ℝ → ℂ} {a'' b'' : ℂ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (hb : HasDerivAt b (b' t) t)
    (ha' : HasDerivAt a' a'' t) (hb' : HasDerivAt b' b'' t) :
    HasDerivAt (fun s => star (a s) * b' s - star (a' s) * b s)
      (star (a t) * b'' - star a'' * b t) t := by
  convert ((has_star ha).mul hb').sub ((has_star ha').mul hb) using 1
  ring

variable {v : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

theorem density_cont (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (density f g) :=
  (hf.continuous.star.mul (dt_smooth hg).continuous).sub
    ((dt_smooth hf).continuous.star.mul hg.continuous)

theorem source_cont (v : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (source v f g) :=
  continuous_const.mul ((hf.continuous.star.mul (dxx_cont hg)).sub
    ((dxx_cont hf).star.mul hg.continuous))

theorem density_deriv (hf : Solves v U f) (hg : Solves v U g) (t x : ℝ) :
    HasDerivAt (fun s => density f g (s,x)) (source v f g (t,x)) t := by
  have h := wronskian (a' := fun s => dt f (s,x)) (b' := fun s => dt g (s,x))
    (has_dt hf.smooth t x) (has_dt hg.smooth t x) (has_dtt hf.smooth t x) (has_dtt hg.smooth t x)
  convert h using 1
  rw [hf.eqn, hg.eqn, source]
  simp only [Complex.star_def, map_sub, map_mul, map_pow, Complex.conj_ofReal]
  ring

theorem flux_deriv (v : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t x : ℝ) :
    HasDerivAt (fun y => flux v f g (t,y)) (source v f g (t,x)) x := by
  have h := wronskian (a' := fun y => dx f (t,y)) (b' := fun y => dx g (t,y))
    (has_dx hf t x) (has_dx hg t x) (has_dxx hf t x) (has_dxx hg t x)
  exact h.const_mul ((v:ℂ)^2)

theorem local_conservation (hf : Solves v U f) (hg : Solves v U g) :
    dt (density f g) = dx (flux v f g) := by
  funext p
  exact (density_deriv hf hg p.1 p.2).deriv.trans (flux_deriv v hf.smooth hg.smooth p.1 p.2).deriv.symm

#print axioms density_cont
#print axioms source_cont
#print axioms density_deriv
#print axioms flux_deriv
#print axioms local_conservation
end ADM.Cone.KG
