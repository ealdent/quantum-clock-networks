import GowdyCrossVolumeMovingBase

/-! # Removing the translation term from the actual ADM one-form -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeMovingForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Cauchy Canonical VolumeForm
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)

variable {ε L t : ℝ} {φ ψ γ : Field}
variable {l T : ℝ → ℝ} {f h g : ℝ → Field} {a dl dT : ℝ}

def energy (ε L : ℝ) (φ ψ : Field) (t : ℝ) :=
  2*π * ∫ x in 0..2*π,
    kinetic (movingQ φ (t,x)) (shiftedP ε L φ (t,x)) (M ε L φ ψ (t,x)) +
    exp (log (L*t)) ^ 2 * gradient (movingQ φ (t,x)) (dx φ (t,x)) (dx ψ (t,x))

theorem energy_eq (ε : ℝ) (hL : 0 < L) (ht : 0 < t) (φ ψ : Field) :
    energy ε L φ ψ t = positiveTerm ε L φ ψ t := by
  unfold energy positiveTerm
  simp only [split_term hL ht]

def generator (ε L : ℝ) (φ ψ : Field) (t : ℝ) :=
  -3*(4*π*ε*L)/4 + (4*π*ε*L)⁻¹ * energy ε L φ ψ t

theorem remove_momentum (hε : ε^2 = 1) (hL : 0 < L) (ht : 0 < t)
    (hφ : Regular φ) (hγ : Regular γ) (he : Equations φ ψ γ) :
    generator ε L φ ψ t =
      logHamiltonian ε L φ ψ t - (∫ x in 0..2*π, shiftedP ε L φ (t,x)) := by
  rw [generator,energy_eq ε hL ht,logHamiltonian_eq hε hL ht hφ hγ he]
  ring

theorem integrated_form (ha : 0 < a) (hε : ε^2 = 1) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (he : Equations (f a) (h a) (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : ∀ x, DifferentiableAt ℝ (fun b => f b (T b,x)) a)
    (hh : ∀ x, DifferentiableAt ℝ (fun b => h b (T b,x)) a)
    (hg : ∀ x, DifferentiableAt ℝ (fun b => g b (T b,x)) a)
    (hq : Continuous (qRate l T f a)) (hy : Continuous (yVelocity T h a))
    (hs : Smooth1 (fun z => node l T f h g z.2 z.1)) :
    (∫ x in 0..2*π, pull ε l T f h g a x) =
      (∫ x in 0..2*π, shiftedP ε (l a) (f a) (T a,x) * rate T f a x +
        M ε (l a) (f a) (h a) (T a,x) * yVelocity T h a x) -
      (4*π*ε*l a) * deriv (readout l T f h g) a -
      generator ε (l a) (f a) (h a) (T a) * deriv (fun b => log (l b*T b)) a := by
  rw [VolumeForm.integrated_form ha hε ht hL hφ hψ hγ he hl hT hf hh hg hq hy hs,
    remove_momentum hε hL ht hφ hγ he]
  let b' := deriv (fun b => log (l b*T b)) a
  let p x := shiftedP ε (l a) (f a) (T a,x)
  let m x := M ε (l a) (f a) (h a) (T a,x)
  have hp : Continuous p := shiftedP_cont _ _ hφ ht
  have hm : Continuous m := M_cont _ _ hφ hψ ht
  have hr (x : ℝ) : p x * rate T f a x + m x * yVelocity T h a x =
      (p x * qRate l T f a x + m x * yVelocity T h a x) - p x * b' := by
    rw [moving_rate hl hT hL ht x (hf x)]
    dsimp only [b']
    ring
  simp_rw [show ∀ x, shiftedP ε (l a) (f a) (T a,x) = p x from fun _ => rfl,
    show ∀ x, M ε (l a) (f a) (h a) (T a,x) = m x from fun _ => rfl,hr]
  rw [intervalIntegral.integral_sub (((hp.mul hq).add (hm.mul hy)).intervalIntegrable _ _)
    ((hp.mul (continuous_const (y := b'))).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const]
  dsimp only [b']
  ring

#print axioms energy
#print axioms energy_eq
#print axioms generator
#print axioms remove_momentum
#print axioms integrated_form

end ADM.Gowdy.Cross.VolumeMovingForm
