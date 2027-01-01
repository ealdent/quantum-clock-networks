import TorusFluctDrift

/-! # Two-sided exponential control of the exact quantum energy -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J B m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}

theorem gronwall {f : ℝ → ℝ} {K : ℝ}
    (hd : ∀ r, |r| ≤ a → ∃ g, HasDerivAt f g r ∧ |g| ≤ K * f r) (ht : |t| ≤ a) :
    f t ≤ exp (K*a) * f 0 := by
  let F (r : ℝ) := exp (-(K*a)*r) * f (r*t)
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ∃ g, HasDerivAt F g r ∧ g ≤ 0 := by
    have h : |r*t| ≤ a := by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans ht
    obtain ⟨g,hg,hb⟩ := hd (r*t) h
    have h1 := hg.scomp r ((hasDerivAt_id' r).mul_const t)
    rw [one_mul,smul_eq_mul] at h1
    have h2 := (((hasDerivAt_id' r).const_mul (-(K*a))).exp).mul h1
    rw [mul_one] at h2
    refine ⟨_,h2,?_⟩
    have h3 : t*g ≤ K*a*f (r*t) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,mul_comm K a,mul_assoc]
      exact mul_le_mul ht hb (abs_nonneg _) ((abs_nonneg _).trans ht)
    exact (show exp (-(K*a)*r) * (-(K*a)) * f (r*t) + exp (-(K*a)*r) * (t*g) ≤ 0 from
      by nlinarith only [mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(K*a)*r)).le])
  have hM : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr => (hi r hr).choose_spec.1.continuousAt.continuousWithinAt)
      (fun r hr => (hi r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro r hr
    obtain ⟨g,hg,h⟩ := hi r (interior_subset hr)
    rwa [hg.deriv]
  have he := hM (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,mul_zero,mul_one,one_mul,zero_mul,Real.exp_zero,Real.exp_neg] at he
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp he

def loadEnergy (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : ↥neutral) (t : ℝ) : ℝ :=
  expect (meter β ρ w t).op (fockPath β ρ w x t)

theorem load_rate (w : Window u a) (ρ : TorusQuantum.Width)
    (hw : ∀ i, β.width i = 1) (hj : ClipBound a J) (hb : Within u a B)
    {x : ↥neutral} (hx : ‖x‖ ≤ 1) (t : ℝ) (ht : |t| ≤ a) :
    ∃ g, HasDerivAt (loadEnergy β ρ w x) g t ∧
      |g| ≤ (4 + budget ρ J B) * loadEnergy β ρ w x t := by
  have hd := meter_deriv β ρ w t
  have hdy (y : Fock AllMode) : HasDerivAt (fun r => (meter β ρ w r).op y)
      (((-4 * inertia (s+t)) • (mom β ρ w).op) y) t := by
    exact ((ContinuousLinearMap.apply ℂ (Fock AllMode) y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have h := heisenberg (B:=fun r => (meter β ρ w r).op)
    (R:=(-4 * inertia (s+t)) • (mom β ρ w).op)
    (clockK β ρ w t).symmetric (fockPath_deriv β ρ w hx t)
    hdy
    (C:=‖(meter β ρ w t).op‖+1)
    (hd.continuousAt.norm.eventually (ge_mem_nhds (by linarith)))
  refine ⟨_,h,?_⟩
  rw [expect,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (meter_bound β ρ w t _)
    (bracket_estimate ht hw hj hb _))

#print axioms gronwall
#print axioms load_rate

end ADM.Quantum.Osgood.Noise
