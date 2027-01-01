import TorusQuadraticTwoPointBase

/-! # Gronwall estimates on trajectories between arbitrary readings -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.TwoPoint
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral Space End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Noise (meter)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L r p : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S A : Finset Site} {l : ℝ}
  {x : ↥neutral}


theorem cost_growth (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ (S : Finset Site) (L l : ℝ), 1 ≤ L → (∀ i ∈ S, siteFreq i ≤ L) →
        0 ≤ l → l ≤ 1 → ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ q, |q| ≤ a → ∀ t, |t| ≤ a →
        square (cost β ρ w S l t) (state β ρ w S l x t) ≤
          C * (square (cost β ρ w S l q) (state β ρ w S l x q) + (β.hbar*L)^2) := by
  obtain ⟨D,hD,hd⟩ := leakage w ρ
  refine ⟨2 * exp (33*(2*a)) * (1 + D^2),by positivity,?_⟩
  intro β hβ S L l hL hS hl hu x hx q hq t ht
  let U := D * β.hbar * L
  let G := cost β ρ w S l
  let v := state β ρ w S l x
  let f := fun r : ℝ => ‖(G r).op (v r)‖^2 + U^2
  have hs (r : ℝ) (hr : |r| ≤ a) : square (G r) (v r) ≤ 2 * f r := by
    refine square_lift (U:=U) ?_ ?_ (hd β hβ S L l r hL hS hl hu hr (G r)
      (cost_value β ρ w S l r) (v r))
    · simpa only [v,state_norm] using (hx : ‖x‖ ≤ 1)
    · exact mul_nonneg (mul_nonneg hD.le β.hbar_pos.le) (by linarith)
  have hf (r : ℝ) (hr : |r| ≤ a) : ∃ g, HasDerivAt f g r ∧ |g| ≤ 33*f r := by
    have hc : Commute (G r).op (driver β ρ w S l r).op := by
      rw [driver_op]
      unfold G Commute SemiconjBy
      rw [mul_smul_comm,smul_mul_assoc]
    obtain ⟨g,hg,hb⟩ := square_rate (driver β ρ w S l r).symmetric hc
      (state_deriv β ρ w S l hx r) (cost_deriv β ρ w S l r)
    refine ⟨g,hg.add_const (U^2),hb.trans ?_⟩
    have hb' := (cost_rate_bound β ρ w S hl r (v r)).trans
      (mul_le_mul_of_nonneg_left (hs r hr) (by norm_num))
    change 2 * ‖(G r).op (v r)‖ * ‖((-4*inertia (s+r)) • (momentumProbe β ρ w S).op) (v r)‖ ≤ _
    unfold f at hb' ⊢
    nlinarith only [hb',sq_nonneg (‖(G r).op (v r)‖ -
      ‖((-4*inertia (s+r)) • (momentumProbe β ρ w S).op) (v r)‖),sq_nonneg U]
  have h0 : f q ≤ (1+D^2) * (square (G q) (v q) + (β.hbar*L)^2) := by
    unfold f U
    have hp := op_square_le (G q) (v q)
    nlinarith only [hp,sq_nonneg (β.hbar*L),mul_nonneg (sq_nonneg D) ((sq_nonneg _).trans hp)]
  refine (hs t ht).trans ((mul_le_mul_of_nonneg_left (Pair.Edge.gronwall_from hf hq ht) (by norm_num)).trans ?_)
  rw [← mul_assoc, mul_assoc (2 * exp (33*(2*a)))]
  exact mul_le_mul_of_nonneg_left h0 (by positivity)


open Noise

theorem load_growth (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ q, |q| ≤ a → ∀ t, |t| ≤ a →
        load β ρ w x t ≤ C * load β ρ w x q := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  refine ⟨exp ((4 + price s c a ρ J) * (2*a)), Real.exp_pos _,?_⟩
  intro β hm x hx q hq t ht
  refine Pair.Edge.gronwall_from ?_ hq ht
  intro r hr
  have hd := meter_deriv β ρ w r
  have hdy (y : Fock AllMode) : HasDerivAt (fun t => (meter β ρ w t).op y)
      (((-4 * inertia (s+r)) • (mom β ρ w).op) y) r :=
    ((ContinuousLinearMap.apply ℂ (Fock AllMode) y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hd
  have h := heisenberg (B:=fun t => (meter β ρ w t).op)
    (R:=(-4 * inertia (s+r)) • (mom β ρ w).op)
    (oscillator β ρ w r).symmetric (path_deriv β ρ w hx r) hdy (C:=‖(meter β ρ w r).op‖+1)
    (hd.continuousAt.norm.eventually (ge_mem_nhds (by linarith)))
  refine ⟨_,h,?_⟩
  rw [expect,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (meter_bound β ρ w r _)
    (oscillator_comm w ρ hr hm hj _))


#print axioms cost_growth
#print axioms load_growth
end ADM.Quantum.Osgood.Quadratic.TwoPoint
