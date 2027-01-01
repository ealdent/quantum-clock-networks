import GowdyArealMixForm

/-! # ADM form on a path with varying area and scale

The exact endpoint is the original integrated endpoint minus its mean
field correction. Both field velocities and the mean velocity are
derivatives along the given path.
-/
noncomputable section
namespace ADM.Gowdy.ArealMix
open Filter MeasureTheory Real Cauchy ArealMean ArealMass ArealReduction
open OrbitFourier (mean)
open ArealCanonical (Q P)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {ε L R s c : ℝ} {d : Data} {φ γ : Field}

variable {z : ArealReduction.Path} {a : ℝ}

def pathMean (z : ArealReduction.Path) (a : ℝ) := mean (z.F a)

def pathCounter (z : ArealReduction.Path) (ε a : ℝ) :=
  ε * z.counter a - counter ε (z.L a) (pathMean z a)

def pathCenter (z : ArealReduction.Path) (a x : ℝ) :=
  Q (z.R a) (z.F a x - pathMean z a)

theorem path_mean_rate (hf : Smooth1 (Function.uncurry z.F)) (ha : 0 < a) :
    HasDerivAt (pathMean z) (mean (z.vel a)) a := by
  simpa only [pathMean, mean, ArealReduction.Path.vel, total, zero_add, Function.uncurry, dt]
    using (total_rate hf ha).div_const (2*π)

theorem path_counter_rate (hv : z.Valid a) (hf : Smooth1 (Function.uncurry z.F))
    (hs : Smooth1 (Function.uncurry z.density)) (ha : 0 < a) (ε : ℝ) :
    HasDerivAt (pathCounter z ε)
      (ε * z.endForm a - dCounter ε (z.L a) (pathMean z a)
        (deriv (fun b => log (z.L b)) a) (mean (z.vel a))) a :=
  ((ArealReduction.Path.counter_rate hs ha).const_mul ε).sub
    (counter_rate ε hv.l.hasDerivAt (path_mean_rate hf ha) hv.hL)

theorem path_mean_trace (ht : Trace d (z.T a) (z.f a)) : pathMean z a = mean d.g :=
  congrArg mean (funext fun x => (ht x).1)

theorem path_center_rate (hv : z.Valid a) (ht : Trace d (z.T a) (z.f a))
    (hf : Smooth1 (Function.uncurry z.F)) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun b => pathCenter z b x)
      (dQ (z.R a) (deriv z.R a) (center d).g
        (fun y => z.vel a y - mean (z.vel a)) x) a := by
  have he := ArealCanonical.Q_hasDerivAt hv.positive hv.dR.differentiableAt.hasDerivAt
    ((hv.f x).hasDerivAt.sub (path_mean_rate hf ha))
  rw [Pi.sub_apply, path_mean_trace ht,
    show z.F a x = d.g x from (ht x).1] at he
  exact he

theorem path_energy (hv : z.Valid a) (ht : Trace d (z.T a) (z.f a)) (ε : ℝ) :
    ε * z.hamiltonian ε a =
      energyAt ε (z.R a) (normalize ε (z.L a) (z.R a) d) (log (z.L a)) := by
  rw [energy_integral hv.hL hv.positive, ArealReduction.Path.hamiltonian,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  have hg : deriv (normalize ε (z.L a) (z.R a) d).g x =
      Q (z.R a) (deriv d.g x) :=
    ((d.g2.differentiable (by norm_num) x).hasDerivAt.const_mul _).deriv
  rw [hg]
  simp only [ArealReduction.Path.energyDensity, ArealReduction.Path.field,
    ArealReduction.Path.conjugate, ArealReduction.Path.F, ArealReduction.Path.U,
    ArealReduction.Path.W, ArealForm.u, (ht x).1, (ht x).2, ht.dx_eq, ArealReduction.normalize]

theorem path_wave (hv : z.Valid a) (ht : Trace d (z.T a) (z.f a)) (ε : ℝ) :
    z.waveForm ε a =
      ∫ x in 0..2*π, (normalize ε (z.L a) (z.R a) d).p x *
        dQ (z.R a) (deriv z.R a) d.g (z.vel a) x := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [hv.qVel_eq]
  simp only [ArealReduction.Path.conjugate, ArealReduction.Path.F, ArealReduction.Path.U,
    ArealForm.u, (ht x).1, (ht x).2, ArealReduction.normalize, dQ]

/-- Mixed coordinates in the ADM one-form with a single integrated endpoint. -/
theorem path_exact (hv : z.Valid a) (hε : ε^2 = 1) (ht : Trace d (z.T a) (z.f a))
    (hf : Smooth1 (Function.uncurry z.F)) (hs : Smooth1 (Function.uncurry z.density))
    (ha : 0 < a) :
    z.admForm ε a + deriv (pathCounter z ε) a =
      shifted ε (z.L a) (mean d.g) (z.L a * z.scaleMomentum ε a) *
          deriv (fun b => log (z.L b)) a +
        p₀ ε (z.L a) d * deriv (pathMean z) a +
        (∫ x in 0..2*π, (center (normalize ε (z.L a) (z.R a) d)).p x *
          deriv (fun b => pathCenter z b x) a) -
        hamiltonian ε (z.R a) (center (normalize ε (z.L a) (z.R a) d))
          (p₀ ε (z.L a) d) (log (z.L a)) * deriv z.R a := by
  rw [(path_counter_rate hv hf hs ha ε).deriv, (path_mean_rate hf ha).deriv,
    path_mean_trace ht]
  simp_rw [fun x => (path_center_rate hv ht hf ha x).deriv]
  have he := one_form hε hv.hL hv.positive d (z.L a * z.scaleMomentum ε a)
    (deriv (fun b => log (z.L b)) a) (deriv z.R a) hv.cf
  rw [← he, ← path_wave hv ht ε, ← path_energy hv ht ε,
    log_rate hv.hL hv.l, ← add_sub_assoc, ArealReduction.Path.integrated hv hε]
  ring

#print axioms pathMean
#print axioms pathCounter
#print axioms pathCenter
#print axioms path_mean_rate
#print axioms path_counter_rate
#print axioms path_mean_trace
#print axioms path_center_rate
#print axioms path_energy
#print axioms path_wave
#print axioms path_exact

end ADM.Gowdy.ArealMix
