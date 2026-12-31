import TorusQuadraticBridgeEnergy

/-! The commutator of position mass and oscillator energy has a
cutoff-independent relative form bound at matched widths. -/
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

open AntiWick.Infinite (embed)
open TorusQuantum (Mode)
open Noise
variable {J : ℝ} {F G : Probe (Mode S)}

def position (y : ChartState) := physicalMass y.2.1

theorem position_smooth : ContDiff ℝ 2 position :=
  physicalMass_smooth.comp contDiff_snd.fst

theorem position_jet (d : ChartState) :
    energyJet position (weaken d) = massJet d := by
  let Q : ChartState →L[ℝ] Coord :=
    (ContinuousLinearMap.fst ℝ Coord Coord).comp (ContinuousLinearMap.snd ℝ ℝ (Coord × Coord))
  have hm := (physicalMass_smooth.differentiable (by norm_num) (Q (weaken d))).hasFDerivAt
  have hh : HasFDerivAt position _ (weaken d) := hm.comp (weaken d) Q.hasFDerivAt
  rw [energyJet,hh.fderiv]
  rfl

theorem position_weight (d : ChartState) (b : Band) :
    Pair.weightedSquare (energyJet position (weaken d)) b ≤
      8 * quadBand 1 d b := by
  have hq := bandSquare_pos d.2.1 b
  have hp := mul_nonneg (inertia_pos d.1).le (bandSquare_pos d.2.2 b)
  simp only [position_jet,Pair.weightedSquare,posBand,momBand,massJet_position,
    massJet_momentum,abs_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  refine add_sq_le.trans ?_
  rw [sq_abs,sq_abs]
  have hb := mul_nonneg (lap_nonneg b) hq
  unfold quadBand
  simp only [bandSquare] at hb hp ⊢
  linarith only [hb,hp]

def massPrice (s a : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) :=
  Pair.gradientFactor s ρ J * 4 * (8 + 8 * (2 + timeBudget s a))

theorem massPrice_nn (s a : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) :
    0 ≤ massPrice s a ρ J := by
  have h := Pair.gradientFactor_nonneg s ρ J
  have ht := timeBudget_pos s a
  unfold massPrice
  positivity

private theorem band_comm (hf : Realizes β ρ w S t position F)
    (hg : Realizes β ρ w S t (quad 1) G) (ht : |t| ≤ a)
    (hm : Pair.Matched s β) (hj : ClipBound a J)
    (z : Labels) (i : Mode S) :
    Pair.freq S i * ‖((hf.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 +
      (1 / Pair.freq S i) * ‖((hg.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 ≤
      (β.hbar * Pair.gradientFactor s ρ J * (8 + 8 * (2 + timeBudget s a))) *
        quadBand 1 (slicePoint β ρ w S t (β.unit • z)) (band (embed S i)) := by
  let d := slicePoint β ρ w S t (β.unit • z)
  let b := band (embed S i)
  let k := Pair.freq S i
  let V := β.hbar * Pair.gradientFactor s ρ J
  have hp : 0 ≤ V := mul_nonneg β.hbar_pos.le (Pair.gradientFactor_nonneg _ _ _)
  have hk : 0 < k := Pair.freq_pos S i
  have h₁ := Pair.matched_gradient hf ht (fun _ _ => position_smooth.contDiffAt) hm hj z i
  have h₂ := Pair.matched_gradient hg ht (fun _ _ => (quad_smooth 1).contDiffAt) hm hj z i
  have hq := h₁.trans (mul_le_mul_of_nonneg_left (position_weight d b) hp)
  have ha := h₂.trans (mul_le_mul_of_nonneg_left
    (quad_weight zero_le_one le_rfl (show d ∈ domain s a from slice_inside w ht _) b) hp)
  have hy : (1/k) * ‖((hg.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 ≤
      V * (8 * (2 + timeBudget s a) * quadBand 1 d b) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    rw [← mul_assoc,show k^2 * (1/k) = k by field_simp]
    exact ha.trans_eq (show V * (8 * (2 + timeBudget s a) * k^2 * quadBand 1 d b) = _ by ring)
  exact (add_le_add hq hy).trans_eq (by unfold V d b; ring)

theorem mass_total (hf : Realizes β ρ w S t position F)
    (hg : Realizes β ρ w S t (quad 1) G) (ht : |t| ≤ a)
    (hm : Pair.Matched s β) (hj : ClipBound a J) (z : Mode S → ℂ) :
    (∑ i : Mode S, (Pair.freq S i * ‖((hf.bdd.dilate β.positive.le).symbol.grad i).val z‖^2 +
      (1 / Pair.freq S i) * ‖((hg.bdd.dilate β.positive.le).symbol.grad i).val z‖^2)) ≤
      β.hbar * (massPrice s a ρ J * (G.dilate β.unit).value z) := by
  let x := put (embed S) 0 z
  let d := slicePoint β ρ w S t (β.unit • x)
  have he : x ∘ embed S = z := put_comp _ _ _
  have hq : (G.dilate β.unit).value z = quad 1 (weaken d) := by
    rw [← he]
    exact hg.apply (β.unit • x)
  have h := (tally (quadBand 1 d) (quadBand_nonneg zero_le_one d) S).trans
    (mul_le_mul_of_nonneg_left (quadBand_sum zero_le_one d S) zero_le_two)
  rw [hq,← he]
  refine (Finset.sum_le_sum fun i _ => band_comm hf hg ht hm hj x i).trans ?_
  rw [← Finset.mul_sum]
  have hV := Pair.gradientFactor_nonneg s ρ J
  have hT := timeBudget_pos s a
  have hu := β.hbar_pos
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold massPrice
  ring

theorem mass_section (hf : Realizes β ρ w S t position F)
    (hg : Realizes β ρ w S t (quad 1) G) (ht : |t| ≤ a)
    (hm : Pair.Matched s β) (hj : ClipBound a J) (x : Fock AllMode) :
    |expect (bracket β.hbar (full β F).op (full β G).op) x| ≤
      massPrice s a ρ J * expect (full β G).op x := by
  rw [← times_mean]
  exact Fluct.tower_comm (F:=(hf.bdd.dilate β.positive.le).symbol)
    (G:=(hg.bdd.dilate β.positive.le).symbol)
    (C:=times (massPrice s a ρ J) (G.dilate β.unit)) β.hbar_pos
    (fun i => (Pair.freq_pos S i).le) (fun i => one_div_nonneg.mpr (Pair.freq_pos S i).le)
    (fun i => by rw [mul_one_div,div_self (Pair.freq_pos S i).ne'])
    (mass_total hf hg ht hm hj) (embed S) x

#print axioms mass_section
#print axioms position_jet
#print axioms mass_total
end ADM.Quantum.Osgood.Quadratic
