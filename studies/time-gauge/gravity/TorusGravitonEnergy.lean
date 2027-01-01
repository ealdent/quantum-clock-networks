import TorusGravitonEnergyBudget

/-! # Uniform quantum energy growth for frequency-matched wave widths -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken)
open TorusAtlas.Clip (Window domain rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
open Noise
variable {s c a t J D : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
  {F G : Probe (Mode S)}

private theorem matched_section (hg : Realizes β ρ w S t vacuumEnergy G)
    (ht : |t| ≤ a) (hw : Matched s β) (hj : ClipBound a J) (hb : Within u a D)
    (x : Fock AllMode) :
    |expect (bracket β.hbar (clockPart β ρ w S t).op (full β G).op) x| ≤
      matchedBudget s a ρ J D * expect (full β G).op x := by
  obtain ⟨F,hf⟩ := realize β ρ w S ht (smooth_remainder w t)
  have he : |expect (bracket β.hbar (full β F).op (full β G).op) x| ≤
      expect (times (matchedBudget s a ρ J D) (full β G)).op x :=
    Fluct.tower_comm (F:=(hf.bdd.dilate β.positive.le).symbol)
      (G:=(hg.bdd.dilate β.positive.le).symbol)
      (C:=times (matchedBudget s a ρ J D) (G.dilate β.unit)) β.hbar_pos
      (fun i => (freq_pos S i).le) (fun i => one_div_nonneg.mpr (freq_pos S i).le)
      (fun i => by rw [mul_one_div,div_self (freq_pos S i).ne'])
      (matched_total hf hg ht hw hj hb) (embed S) x
  rwa [sub_value hf hg ht,cancel,times_mean] at he

theorem matched_bracket (ht : |t| ≤ a) (hw : Matched s β)
    (hj : ClipBound a J) (hb : Within u a D) (x : Fock AllMode) :
    |expect (bracket β.hbar (clockK β ρ w t).op (meter β ρ w t).op) x| ≤
      matchedBudget s a ρ J D * expect (meter β ρ w t).op x := by
  choose G hg using fun S => realize β ρ w S ht (smooth_energy s a)
  have hm := limit_meter hg ht
  have hk := limit_clock β ρ w t
  have hd := ((hk.mul hm).sub (hm.mul hk)).const_smul (Complex.I / (β.hbar:ℂ))
  have hc : Continuous (fun A : Fock AllMode →L[ℂ] Fock AllMode => expect A x) := by
    unfold expect
    fun_prop
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hd).abs
    ((hc.continuousAt.tendsto.comp hm).const_mul (matchedBudget s a ρ J D))
    (Eventually.of_forall fun S => matched_section (hg S) ht hw hj hb x)

theorem matched_rate (w : Window u a) (ρ : TorusQuantum.Width)
    (hw : Matched s β) (hj : ClipBound a J) (hb : Within u a D)
    {x : ↥neutral} (hx : ‖x‖ ≤ 1) (t : ℝ) (ht : |t| ≤ a) :
    ∃ g, HasDerivAt (loadEnergy β ρ w x) g t ∧
      |g| ≤ (4 + matchedBudget s a ρ J D) * loadEnergy β ρ w x t := by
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
    (matched_bracket ht hw hj hb _))

/-- One constant controls the entire window for every matched frame, every
positive Planck scale and every neutral vector in the closed unit ball.
The common shear width is arbitrary and fixed. -/
theorem energy_growth (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ t, |t| ≤ a →
      loadEnergy β ρ w x t ≤ C * loadEnergy β ρ w x 0 := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  obtain ⟨D,_,hb⟩ := einstein_sum w
  exact ⟨exp ((4 + matchedBudget s a ρ J D) * a),Real.exp_pos _,fun β hw x hx _ ht =>
    gronwall (matched_rate w ρ hw hj hb hx) ht⟩

#print axioms matched_bracket
#print axioms matched_rate
#print axioms energy_growth

end ADM.Quantum.Osgood.Pair
