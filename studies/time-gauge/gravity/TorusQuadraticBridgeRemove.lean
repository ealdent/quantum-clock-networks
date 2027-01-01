import TorusQuadraticBridgeTransport

/-! Remove both the mass and the finite cutoff. Only the temporary
comparison path needs a second moment estimate after launch. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open Noise (meter)
variable {p : ℝ} {x : ↥neutral}

theorem oscillator_error (w : Window u a) :
    ∃ C > (0:ℝ), ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (L p t : ℝ),
    0 ≤ p → p ≤ 1 → exp (-L) ≤ p^19 → |t| ≤ a → ∀ x y : Fock AllMode,
      p^17 * ‖⟪x,((oscillator β ρ w t).op - (driver β ρ w (modes L) (p^2) t).op) y⟫_ℂ‖ ≤
        C * (p^18 * expect (meter β ρ w t).op x +
          2 * square (cost β ρ w (modes L) (p^2) t) y +
          p^36 * (‖x‖^2 + (1+2*(tailBound s a)^2) * ‖y‖^2)) := by
  let H := exp (s+a)/|c|
  let J := tailBound s a
  have hJ : 0 ≤ J := tailBound_nonneg _ _
  have hH : 0 ≤ H := by unfold H; positivity
  let C := 1 + H*(1+J)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro β ρ L p t hp hu he ht
  apply matrix_bound hp
  intro z X Y hx hy
  let E := vacuumEnergy (weaken (Noise.phasePoint β ρ w t z))
  have hE : 0 ≤ E := vacuumEnergy_pos _
  have hF : |-exp (s+t) / c| ≤ H := by
    rw [abs_div,abs_neg,abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).2]))
      (abs_nonneg _)
  have hk := cut_bounds L (Noise.point_mem β ρ w ht z) (sq_nonneg p) (pow_le_one₀ hp hu)
  rw [oscillator_value,driver_value,← mul_sub,abs_mul,Noise.meter_value,Noise.energy,cost_value]
  have hg : H * (p^2*E+J*exp (-L)) ≤ C * (E ^ ((9:ℝ)/8) + p^2*E+p^19) := by
    have h₁ : H ≤ C := by unfold C; nlinarith only [mul_nonneg hH hJ]
    have h₂ : H*J ≤ C := by unfold C; linarith only [hH]
    rw [mul_add H,← mul_assoc H J,mul_add C]
    exact add_le_add (mul_le_mul h₁
      (le_add_of_nonneg_left (Real.rpow_nonneg hE _)) (by positivity) hC.le)
      (mul_le_mul h₂ he (Real.exp_pos _).le hC.le)
  have h := (mul_le_mul hF hk.2.2 (abs_nonneg _) hH).trans hg
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (pow_nonneg hp 17)) hx) hy).trans ?_
  rw [mul_left_comm,mul_assoc C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (young hp hu hE hJ
    (hk.2.1.trans (add_le_add_left (mul_le_mul_of_nonneg_left he hJ) _)) hx hy) hC.le

theorem remove_regulator (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L p : ℝ, 1 ≤ L → 0 < p → p ≤ 1 → exp (-L) ≤ p^19 → β.hbar * L ≤ p^18 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → square (meter β ρ w 0) x.val ≤ p^36 →
      ∀ t, |t| ≤ a → β.hbar * ‖evolution β ρ w t x - reference β ρ w L p t x‖^2 ≤
        C * |t| * p^19 := by
  obtain ⟨A,hA,h1⟩ := load_growth w ρ
  obtain ⟨C,hC,h3⟩ := oscillator_error w
  obtain ⟨D,hD,hd⟩ := form_control w ρ hA hC
  refine ⟨2*D,by positivity,?_⟩
  intro β hm L p hL hp hu ht hb x hx he t hr
  let S := modes L
  have hb' (r : ℝ) (h : |r| ≤ a) : ‖⟪path β ρ w x r,
      ((oscillator β ρ w r).op - (driver β ρ w S (p^2) r).op)
        (state β ρ w S (p^2) x r)⟫_ℂ‖ ≤ D*p^19 :=
    hd β hm L p hL hp hu hb x hx he r h (path β ρ w x r)
      ((path_norm _ _ _ _ _).trans_le hx) (h1 β hm x hx r h) _ (h3 β ρ L p r hp.le hu ht h _ _)
  change β.hbar * ‖path β ρ w x t - state β ρ w S (p^2) x t‖^2 ≤ _
  refine (path_comparison (X:=path β ρ w x) (Y:=state β ρ w S (p^2) x)
    (A:=fun r => (oscillator β ρ w r).op) (B:=fun r => (driver β ρ w S (p^2) r).op)
    β.hbar_pos (path_deriv β ρ w hx) (state_deriv β ρ w S (p^2) hx)
    (fun r => (oscillator β ρ w r).symmetric) hb'
    ((path_start β ρ w x).trans (state_start β ρ w S (p^2) x).symm) hr
    ((path_norm β ρ w x t).trans (path_norm β ρ w x 0).symm)
    ((state_norm β ρ w S (p^2) x t).trans (path_norm β ρ w x 0).symm)).trans_eq ?_
  ring

/-- Neither cutoff nor artificial position mass enters either propagator.
The two parameters are used only to verify the error estimate. -/
theorem uncut (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L p : ℝ, 1 ≤ L → 0 < p → p ≤ 1 → exp (-L) ≤ p^19 → β.hbar * L ≤ p^18 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → square (meter β ρ w 0) x.val ≤ p^36 →
      ∀ t, |t| ≤ a → β.hbar * ‖clockU β ρ w t x - evolution β ρ w t x‖^2 ≤
        C * |t| * p^19 := by
  obtain ⟨A,hA,ha⟩ := comparison w ρ
  obtain ⟨B,hB,hb⟩ := remove_regulator w ρ
  refine ⟨2*(A+B),by positivity,?_⟩
  intro β hm L p hL hp hu ht hd x hx he t hr
  have h := dist_triangle (clockU β ρ w t x) (reference β ρ w L p t x) (evolution β ρ w t x)
  rw [dist_comm (reference β ρ w L p t x)] at h
  simp only [dist_eq_norm] at h
  have hc := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le) β.hbar_pos.le
  linarith only [hc,ha β hm L p hL hp hu ht hd x hx he t hr,
    hb β hm L p hL hp hu ht hd x hx he t hr]

#print axioms oscillator_error
#print axioms remove_regulator
#print axioms uncut
end ADM.Quantum.Osgood.Quadratic
