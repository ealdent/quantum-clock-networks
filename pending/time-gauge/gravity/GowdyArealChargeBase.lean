import GowdyFlowDerivative

/-! # Differentiating the residual Gowdy circle momentum

The field is the canonical coordinate and p is its canonical momentum.
The affine expansion only needs the regularity already in Cauchy.Data.
Smooth periodic data ensure the translation generator is itself a smooth datum.
-/
noncomputable section
namespace ADM.Gowdy.ArealCharge
open Cauchy Real Filter Set
open scoped ContDiff Topology ENat
set_option maxHeartbeats 860000
set_option maxRecDepth 2600

structure Smooth (d : Data) : Prop where
  circle : d.Circle
  g : ContDiff ℝ ∞ d.g
  p : ContDiff ℝ ∞ d.p

def zero : Data := ⟨fun _ => 0, fun _ => 0, contDiff_const, contDiff_const⟩

def scale (a : ℝ) (d : Data) : Data where
  g x := a * d.g x
  p x := a * d.p x
  g2 := contDiff_const.mul d.g2
  p1 := contDiff_const.mul d.p1

def line (d h : Data) (t : ℝ) : Data where
  g x := d.g x + t * h.g x
  p x := d.p x + t * h.p x
  g2 := d.g2.add (contDiff_const.mul h.g2)
  p1 := d.p1.add (contDiff_const.mul h.p1)

variable {d e h v : Data}

theorem smooth_zero : Smooth zero :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, contDiff_const, contDiff_const⟩

theorem Smooth.scaled (hd : Smooth d) (a : ℝ) : Smooth (scale a d) := by
  refine ⟨⟨?_,?_⟩, contDiff_const.mul hd.g, contDiff_const.mul hd.p⟩
  · exact fun x => congrArg (a * ·) (hd.circle.1 x)
  exact fun x => congrArg (a * ·) (hd.circle.2 x)

theorem Smooth.affine (hd : Smooth d) (hh : Smooth h) (t : ℝ) : Smooth (line d h t) := by
  refine ⟨⟨?_,?_⟩, hd.g.add (contDiff_const.mul hh.g), hd.p.add (contDiff_const.mul hh.p)⟩
  · intro x
    simp only [line, hd.circle.1 x, hh.circle.1 x]
  intro x
  simp only [line, hd.circle.2 x, hh.circle.2 x]

def generator (d : Data) (hd : Smooth d) : Data := d.spatial hd.g hd.p 1

theorem smooth_generator (hd : Smooth d) : Smooth (generator d hd) :=
  ⟨Data.spatial_circle hd.circle hd.g hd.p 1,
    ContDiff.iterate_deriv 1 hd.g, ContDiff.iterate_deriv 1 hd.p⟩

theorem translation_velocity (hd : Smooth d) (x : ℝ) :
    HasDerivAt (fun t => d.g (x + t)) ((generator d hd).g x) 0 ∧
    HasDerivAt (fun t => d.p (x + t)) ((generator d hd).p x) 0 := by
  have h (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
      HasDerivAt (fun t => f (x + t)) (deriv f x) 0 := by
    simpa only [Function.comp_def, add_zero, mul_one] using
      (hf (x + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
  exact ⟨h _ (d.g2.differentiable (by norm_num)), h _ (d.p1.differentiable le_rfl)⟩

theorem momentum_line (d h : Data) (t : ℝ) :
    (line d h t).momentum = d.momentum + t * Data.polar d h + t^2 * h.momentum := by
  have hm (u : Data) : Continuous (fun x => u.p x * deriv u.g x) :=
    u.p1.continuous.mul (u.g2.continuous_deriv (by norm_num))
  have hp : Continuous (fun x => d.p x * deriv h.g x + deriv d.g x * h.p x) :=
    (d.p1.continuous.mul (h.g2.continuous_deriv (by norm_num))).add
      ((d.g2.continuous_deriv (by norm_num)).mul h.p1.continuous)
  have hder (x : ℝ) : deriv (line d h t).g x = deriv d.g x + t * deriv h.g x :=
    ((d.g2.differentiable (by norm_num) x).hasDerivAt.add
      ((h.g2.differentiable (by norm_num) x).hasDerivAt.const_mul t)).deriv
  have hp' := continuous_const (y := t) |>.mul hp
  have hh' := continuous_const (y := t^2) |>.mul (hm h)
  unfold Data.momentum Data.polar
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hm d).intervalIntegrable _ _) (hp'.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (((hm d).add hp').intervalIntegrable _ _)
      (hh'.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [hder]
  simp only [line]
  ring

theorem momentum_polar (d h : Data) :
    HasDerivAt (fun t => (line d h t).momentum) (Data.polar d h) 0 := by
  simp_rw [momentum_line]
  have hi := hasDerivAt_id' (0:ℝ)
  simpa using ((hi.mul_const (Data.polar d h)).const_add d.momentum).add
    ((hi.pow 2).mul_const h.momentum)

theorem generator_pair (hd : Smooth d) (hh : h.Circle) :
    Data.omega (generator d hd) h = Data.polar d h :=
  Data.omega_deriv hd.circle hh rfl rfl

/-- With the canonical pairing in this order the Hamiltonian vector is +∂x. -/
theorem momentum_deriv (hd : Smooth d) (hh : h.Circle) :
    HasDerivAt (fun t => (line d h t).momentum) (Data.omega (generator d hd) h) 0 := by
  rw [generator_pair hd hh]
  exact momentum_polar d h

#print axioms Smooth
#print axioms zero
#print axioms scale
#print axioms line
#print axioms smooth_zero
#print axioms Smooth.scaled
#print axioms Smooth.affine
#print axioms generator
#print axioms smooth_generator
#print axioms translation_velocity
#print axioms momentum_line
#print axioms momentum_polar
#print axioms generator_pair
#print axioms momentum_deriv
end ADM.Gowdy.ArealCharge
