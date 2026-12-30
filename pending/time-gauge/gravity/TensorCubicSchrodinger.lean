import TensorCubicFactors

/-! # The three-coordinate Schrödinger operator on separated factors -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

abbrev Wave3 := ℝ → ℝ → ℝ → ℝ → ℂ

def separated (A : ℝ → ℂ) (f g h : One) : Wave3 := fun t x y w =>
  A t * (f t x * g t y * h t w)

def free (T : Triple) (c : ℝ) (ψ : Wave3) : Wave3 := fun t x y w =>
  Complex.I * deriv (fun r => ψ r x y w) t + invVol c t *
    (deriv (deriv (fun r => ψ t r y w)) x +
     deriv (deriv (fun r => ψ t x r w)) y +
     deriv (deriv (fun r => ψ t x y r)) w) -
  (potential c T.x t x + potential c T.y t y + potential c T.z t w) * ψ t x y w

variable {T : Triple} {c k : ℝ} {f g h : One} {ρ σ τ A : ℝ → ℂ}

theorem Factor.scaled (hf : Factor c k f ρ) (t x : ℝ) (a b : ℂ) :
    deriv (deriv (fun u => a * f t u * b)) x = a * deriv (deriv (f t)) x * b := by
  have e : deriv (fun u => a * f t u * b) = fun u => a * deriv (f t) u * b :=
    funext fun u => (((hf.space t u).hasDerivAt.const_mul a).mul_const b).deriv
  rw [e]
  exact (((hf.second t x).hasDerivAt.const_mul a).mul_const b).deriv

theorem free_apply (hf : Factor c T.x f ρ) (hg : Factor c T.y g σ)
    (hh : Factor c T.z h τ) {t : ℝ} (hA : DifferentiableAt ℝ A t) (x y w : ℝ) :
    free T c (separated A f g h) t x y w =
    (Complex.I * deriv A t + A t * (ρ t + σ t + τ t)) * (f t x * g t y * h t w) := by
  have dx : (fun r => separated A f g h t r y w) =
      (fun r => A t * f t r * (g t y * h t w)) := by funext; unfold separated; ring
  have dy : (fun r => separated A f g h t x r w) =
      (fun r => (A t * f t x) * g t r * h t w) := by funext; unfold separated; ring
  have dw : (fun r => separated A f g h t x y r) =
      (fun r => (A t * (f t x * g t y)) * h t r * 1) := by funext; unfold separated; ring
  have dt := hA.hasDerivAt.mul (((hf.time t x).hasDerivAt.mul
    (hg.time t y).hasDerivAt).mul (hh.time t w).hasDerivAt)
  rw [free,dx,dy,dw,hf.scaled,hg.scaled,hh.scaled]
  unfold separated
  rw [show deriv (fun r => A r * (f r x * g r y * h r w)) t = _ from dt.deriv]
  simp only [Pi.mul_apply]
  linear_combination
    (A t * g t y * h t w) * hf.eqn t x +
    (A t * f t x * h t w) * hg.eqn t y +
    (A t * f t x * g t y) * hh.eqn t w

#print axioms Factor.scaled
#print axioms free_apply

end ADM.Quantum.HJ.TensorCubic
