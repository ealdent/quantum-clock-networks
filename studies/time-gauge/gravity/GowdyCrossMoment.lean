import GowdyCrossMomentSample
import GowdyCrossMomentTheta
import GowdyCrossMomentEnergy

/-! # Canonical splitting on physical area slices

The ADM one-form needs the exact variation of ε L γ. The positive
Hamiltonian equals L T times the integral of the original wave energy
density. Normalizing the first oscillator by the changing physical area
adds a separate term to the signed generator. -/

noncomputable section
namespace ADM.Gowdy.Cross.Moment
open Real Cauchy
open OrbitFourier (mean)
open ArealMean (center center_deriv center_means totalP totalP_eq)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {ε L R T : ℝ} {d j : Data} {φ ψ γ : Field}

theorem Sample.energy_density (h : Sample ε L T φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (ht : 0 < T) (x : ℝ) :
    (d.p x)^2 / (2*L) + potential L T d j x = L*T * density φ ψ (T,x) := by
  rw [potential,h.q,h.p,h.qx,h.impulse,h.yx,Canonical.M,Canonical.v,
    density,Gowdy.energy,Gowdy.energy,weight,exp_neg]
  simp only [mul_pow,hε,one_mul]
  have hx := exp_pos (2 * φ (T,x))
  field_simp
  ring

theorem Sample.energy (h : Sample ε L T φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (ht : 0 < T) :
    logHamiltonian L T d j = L*T * ∫ x in 0..2*π, density φ ψ (T,x) := by
  rw [logHamiltonian,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => h.energy_density hε hL ht x

theorem Sample.on_shell (h : Sample ε L T φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (ht : 0 < T) (hw : Equations φ ψ γ) :
    L*T * (∫ x in 0..2*π, dt γ (T,x)) =
      reduced L T (P d j) (center d) (shape d j) := by
  rw [reduced,← hamiltonian_split hL,h.energy hε hL ht]
  exact congrArg (L*T * ·) (intervalIntegral.integral_congr fun x _ => (hw (T,x) ht).2.2.1)

theorem Sample.normalized_energy (h : Sample ε L (R/L) φ ψ d j) {e k : Data}
    (hc : Canonical.Slice ε L R φ ψ e k) (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    R * Canonical.energyAt ε R e k (log L) = ε * (logHamiltonian L (R/L) d j +
      ∫ x in 0..2*π, L * φ (R/L,x) * (ArealForm.u φ (R/L,x) + φ (R/L,x)/2) / 2) := by
  have ht := div_pos hR hL
  have hc₁ := space_cont (Canonical.density_smooth hφ hψ).cont ht
  have hg : Continuous (fun x => φ (R/L,x)) := (snapshot hφ ht).g2.continuous
  have hu : Continuous (fun x => ArealForm.u φ (R/L,x)) := (snapshot hφ ht).p1.continuous
  have hc₂ := ((continuous_const (y := L) |>.mul hg).mul (hu.add (hg.div_const 2))).div_const 2
  rw [hc.energy hL hR hφ.regular,h.energy hε hL ht,mul_div_cancel₀ _ hL.ne',
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((continuous_const.mul hc₁).intervalIntegrable _ _)
      (hc₂.intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [Canonical.generator,Canonical.energy_eq hε hL (z := (R/L,x)) ht]
  simp only [mul_div_cancel₀ _ hL.ne']
  field_simp

/-- The velocity of the mean in log area agrees with differentiating the signed
Hamiltonian in its conjugate momentum. The exchange term remains in that velocity. -/
theorem Sample.mean_rate (h : Sample ε L T φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (ht : 0 < T) (hφ : Smooth2 φ) :
    HasDerivAt (fun a => mean (fun x => φ (T * exp a,x)))
      (deriv (fun k => ε * reduced L T k (center d) (shape d j)) (P d j)) 0 := by
  have hf : Smooth1 φ := fun z hz => (hφ.at_point z hz).of_le (by norm_num)
  have hp : HasDerivAt (fun t => mean (fun x => φ (t,x)))
      ((∫ x in 0..2*π, dt φ (T,x))/(2*π)) (T * exp 0) := by
    simpa only [mean,total,zero_add,exp_zero,mul_one] using
      (ArealReduction.total_rate hf ht).div_const (2*π)
  have ha : HasDerivAt (fun a => T * exp a) T 0 := by
    simpa only [exp_zero,mul_one] using (Real.hasDerivAt_exp (0:ℝ)).const_mul T
  have he (c : ℝ) : ε * (ε*L*(T*c)/(2*π*L)) = c/(2*π)*T := by
    rw [show ε * (ε*L*(T*c)/(2*π*L)) = ε^2 * (L*T*c)/(2*π*L) by ring,hε]
    field_simp
  refine (hp.comp 0 ha).congr_deriv ?_
  rw [((reduced_rate _ _ _ _ _).const_mul ε).deriv,P_add_D,totalP,funext h.p,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,he]

variable {f h g : ℝ → Field} {a : ℝ} {df dh dg : ℝ → ℝ}

/-- Variation at fixed scale and fixed area, including the exact γ endpoint. -/
theorem Sample.pull_fixed (hs : Sample ε L T (f a) (h a) d j) (hL : 0 < L) (ht : 0 < T)
    (hf : Regular (f a)) (hh : Regular (h a)) (hg : Regular (g a))
    (hdf : ∀ x, HasDerivAt (fun b => f b (T,x)) (df x) a)
    (hdh : ∀ x, HasDerivAt (fun b => h b (T,x)) (dh x) a)
    (hdg : ∀ x, HasDerivAt (fun b => g b (T,x)) (dg x) a) :
    (∫ x in 0..2*π, Canonical.pull ε (fun _ => L) (fun _ => T) f h g a x +
      ε*L*dg x) = theta d j df dh := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [Canonical.pullback ε ht hL hf hh hg (hasDerivAt_const a L) (hasDerivAt_const a T)
    (hdf x) (hdh x) (hdg x),hs.p,hs.impulse,Canonical.M,ArealForm.u]
  dsimp only
  ring

theorem Sample.pull_split (hs : Sample ε L T (f a) (h a) d j) (hL : 0 < L) (ht : 0 < T)
    (hf : Regular (f a)) (hh : Regular (h a)) (hg : Regular (g a))
    (hdf : ∀ x, HasDerivAt (fun b => f b (T,x)) (df x) a)
    (hdh : ∀ x, HasDerivAt (fun b => h b (T,x)) (dh x) a)
    (hdg : ∀ x, HasDerivAt (fun b => g b (T,x)) (dg x) a)
    (hc : Continuous df) (hd : Continuous dh) :
    (∫ x in 0..2*π, Canonical.pull ε (fun _ => L) (fun _ => T) f h g a x +
      ε*L*dg x) = P d j * mean df +
        (∫ x in 0..2*π, (center d).p x * (df x - mean df)) +
        (∫ x in 0..2*π, (shape d j).p x * deltaB d j df dh x) :=
  (hs.pull_fixed hL ht hf hh hg hdf hdh hdg).trans (theta_split d j hc hd)

#print axioms Sample.energy_density
#print axioms Sample.energy
#print axioms Sample.on_shell
#print axioms Sample.normalized_energy
#print axioms Sample.mean_rate
#print axioms Sample.pull_fixed
#print axioms Sample.pull_split

end ADM.Gowdy.Cross.Moment
