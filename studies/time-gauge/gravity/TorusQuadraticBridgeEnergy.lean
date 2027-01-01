import TorusQuadraticBridgeMoment
import TorusQuadraticLeak

/-! Uniform second moment of the independent evolution. -/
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

theorem cost_rate_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (S : Finset Site) (hl : 0 ≤ l) (t : ℝ) (x : Fock AllMode) :
    ‖((-4 * inertia (s+t)) • (momentumProbe β ρ w S).op) x‖ ^ 2 ≤
        4 ^ 2 * square (cost β ρ w S l t) x := by
  rw [← Complex.coe_smul,← Noise.times_op,← square_times]
  refine (op_square_le _ _).trans (square_mono (fun z => ?_) x)
  let d := cutoff S (Noise.phasePoint β ρ w t z)
  have hm : (momentumProbe β ρ w S).value z = physicalMass (weakCoord d.2.2) := by
    change physicalMass (cutoff S (weaken (Noise.phasePoint β ρ w 0 z))).2.2 = _
    rw [← TorusAtlas.Clip.commute]
    rfl
  change |-4 * inertia (s+t) * (momentumProbe β ρ w S).value z| ≤ 4 * (cost β ρ w S l t).value z
  rw [hm,cost_value,quad_eval,neg_mul,neg_mul,abs_neg,abs_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (inertia_pos _).le) (physicalMass_pos _)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (stiffness_pos _) (mul_nonneg hl (physicalMass_pos _)))) (by norm_num)

theorem cost_growth (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ (S : Finset Site) (L l : ℝ), 1 ≤ L → (∀ i ∈ S, siteFreq i ≤ L) →
        0 ≤ l → l ≤ 1 → ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ t, |t| ≤ a →
        square (cost β ρ w S l t) (state β ρ w S l x t) ≤
          C * (square (cost β ρ w S l 0) x.val + (β.hbar*L)^2) := by
  obtain ⟨D,hD,hd⟩ := leakage w ρ
  refine ⟨2 * exp (33*a) * (1 + D^2),by positivity,?_⟩
  intro β hβ S L l hL hS hl hu x hx t ht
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
  have h0 : f 0 ≤ (1+D^2) * (square (G 0) x.val + (β.hbar*L)^2) := by
    unfold f v U
    rw [state_start]
    have hp := op_square_le (G 0) x.val
    nlinarith only [hp,sq_nonneg (β.hbar*L),mul_nonneg (sq_nonneg D) ((sq_nonneg _).trans hp)]
  refine (hs t ht).trans ((mul_le_mul_of_nonneg_left (Noise.gronwall hf ht) (by norm_num)).trans ?_)
  rw [← mul_assoc, mul_assoc (2 * exp (33*a))]
  exact mul_le_mul_of_nonneg_left h0 (by positivity)

#print axioms cost_rate_bound
#print axioms cost_growth
end ADM.Quantum.Osgood.Quadratic
