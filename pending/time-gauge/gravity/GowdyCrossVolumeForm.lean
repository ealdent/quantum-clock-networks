import GowdyCrossVolumeFormAction

/-! # The full ADM form with geometric log volume

The global scale k is conjugate to the mean log volume G with term
−k dG. In log area time the generator has the form P − 3k/4 + C/k.
The two wave variables are q=φ+log L and ψ, with momenta p and M.
-/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Real Cauchy Canonical
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def logHamiltonian (ε L : ℝ) (φ ψ : Field) (t : ℝ) :=
  ∫ x in 0..2*π, logGenerator ε L φ ψ (t,x)

def waveTerm (ε L : ℝ) (φ ψ : Field) (t x : ℝ) :=
  radiation (L*t) (shiftedQ L φ (t,x)) (shiftedP ε L φ (t,x))
    (dx φ (t,x)) (M ε L φ ψ (t,x)) (dx ψ (t,x))

def positiveTerm (ε L : ℝ) (φ ψ : Field) (t : ℝ) :=
  2*π * ∫ x in 0..2*π, waveTerm ε L φ ψ t x

variable {ε L t : ℝ} {φ ψ γ : Field}
variable {l T : ℝ → ℝ} {f h g : ℝ → Field} {a dl dT : ℝ}

theorem positiveTerm_nonneg (ε L : ℝ) (φ ψ : Field) (t : ℝ) :
    0 ≤ positiveTerm ε L φ ψ t :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity)
    (fun _ _ => radiation_nonneg _ _ _ _ _ _))

theorem shiftedP_cont (ε L : ℝ) (hφ : Regular φ) (ht : 0 < t) :
    Continuous (fun x => shiftedP ε L φ (t,x)) := by
  have hv : Continuous (fun x => dt φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.xt (t,x) ht).continuousAt
  exact continuous_const.mul ((continuous_const.mul hv).sub continuous_const)

theorem M_cont (ε L : ℝ) (hφ : Regular φ) (hψ : Regular ψ) (ht : 0 < t) :
    Continuous (fun x => M ε L φ ψ (t,x)) := by
  have hf : Continuous (fun x => φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.x (t,x) ht).continuousAt
  have hv : Continuous (fun x => dt ψ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hψ.xt (t,x) ht).continuousAt
  exact continuous_const.mul
    (((Real.continuous_exp.comp (continuous_const.mul hf)).div_const t).mul hv)

theorem logHamiltonian_eq (hε : ε^2 = 1) (hL : 0 < L) (ht : 0 < t)
    (hφ : Regular φ) (hγ : Regular γ) (he : Equations φ ψ γ) :
    logHamiltonian ε L φ ψ t =
      (∫ x in 0..2*π, shiftedP ε L φ (t,x)) - 3*(4*π*ε*L)/4 +
      (4*π*ε*L)⁻¹ * positiveTerm ε L φ ψ t := by
  let k := 4*π*ε*L
  let D (x : ℝ) := shiftedP ε L φ (t,x) - 3*k/(8*π)
  have hc := shiftedP_cont ε L hφ ht
  have hd : Continuous D := hc.sub continuous_const
  have hh := logGenerator_cont hε hL he hγ ht
  have hw : Continuous (fun x => (2*π/k)*waveTerm ε L φ ψ t x) := by
    refine (hh.sub hd).congr (fun x => ?_)
    change D x + (2*π/k)*waveTerm ε L φ ψ t x - D x = _
    exact add_sub_cancel_left _ _
  change (∫ x in 0..2*π, D x + (2*π/k)*waveTerm ε L φ ψ t x) =
    (∫ x in 0..2*π, shiftedP ε L φ (t,x)) - 3*k/4 + k⁻¹ * positiveTerm ε L φ ψ t
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hw.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  dsimp only [D]
  rw [intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,positiveTerm]
  have hp := pi_pos
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity)
    (fun e => by simp [e] at hε)) hL.ne'
  field_simp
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
      (∫ x in 0..2*π, shiftedP ε (l a) (f a) (T a,x) * qRate l T f a x +
        M ε (l a) (f a) (h a) (T a,x) * yVelocity T h a x) -
      (4*π*ε*l a) * deriv (readout l T f h g) a -
      logHamiltonian ε (l a) (f a) (h a) (T a) * deriv (fun b => log (l b*T b)) a := by
  have hw := ((shiftedP_cont ε (l a) hφ ht).mul hq).add ((M_cont ε (l a) hφ hψ ht).mul hy)
  have hd : Continuous (fun x => 2*ε*l a * deriv (node l T f h g x) a) :=
    continuous_const.mul (space_cont hs.dt_cont ha)
  have hc := (logGenerator_cont hε hL he hγ ht).mul
    (continuous_const (y := deriv (fun b => log (l b*T b)) a))
  simp_rw [fun x => local_form hε ht hL hφ hψ hγ he hl hT (hf x).hasDerivAt
    (hh x).hasDerivAt (hg x).hasDerivAt]
  rw [intervalIntegral.integral_sub ((hw.sub hd).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_sub
    (hw.intervalIntegrable _ _) (hd.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,logHamiltonian,
    (readout_rate ha hL hl.continuousAt hs).deriv]
  have hp := pi_pos
  field_simp
  ring

#print axioms logHamiltonian
#print axioms waveTerm
#print axioms positiveTerm
#print axioms positiveTerm_nonneg
#print axioms shiftedP_cont
#print axioms M_cont
#print axioms logHamiltonian_eq
#print axioms integrated_form

end ADM.Gowdy.Cross.VolumeForm
