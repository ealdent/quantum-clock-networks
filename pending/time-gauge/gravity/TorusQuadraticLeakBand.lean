import TorusQuadraticBridgeBase

/-! # The quadratic differential and its frequency-weighted estimate

Keeping the factor `l + lapWeight` avoids dividing by the mass of a shear slot at `l = 0`. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord cutoff weakCoord weaken)
open TorusAtlas.Clip (Window domain)
open TorusQuantum (Mode)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode embed)
open AntiWick.Infinite.Packet (Labels)
open Noise
open scoped ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
variable {s c a t J l L : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site}

theorem quad_jet (l : ℝ) (d : ChartState) :
    energyJet (quad l) (weaken d) = vacuumJet d + (l-1) • massJet d := by
  let Q : ChartState →L[ℝ] Coord :=
    (ContinuousLinearMap.fst ℝ Coord Coord).comp (ContinuousLinearMap.snd ℝ ℝ (Coord × Coord))
  have h0 : quad l = vacuumEnergy + (fun y => (l-1) * (physicalMass ∘ Q) y) := by
    funext y
    change stiffness y.2.1 + l * physicalMass y.2.1 + inertia y.1 * physicalMass y.2.2 =
      vacuumEnergy y + (l-1) * physicalMass y.2.1
    unfold vacuumEnergy
    ring
  have hv := (vacuumEnergy_smooth.differentiable (by norm_num) (weaken d)).hasFDerivAt
  have hm := (physicalMass_smooth.differentiable (by norm_num) (Q (weaken d))).hasFDerivAt
  have h := hv.add ((hm.comp (weaken d) Q.hasFDerivAt).const_mul (l-1))
  rw [h0,energyJet,h.fderiv]
  rfl

theorem quad_position (l : ℝ) (d : ChartState) (b : Band) (k : Fin 2) :
    energyJet (quad l) (weaken d) (0,basisBand b k,0) =
      2 * (l+lapWeight b) * bandRead d.2.1 b k := by
  rw [quad_jet,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    vacuum_position,massJet_position]
  ring

theorem quad_momentum (l : ℝ) (d : ChartState) (b : Band) (k : Fin 2) :
    energyJet (quad l) (weaken d) (0,0,basisBand b k) =
      2 * inertia d.1 * bandRead d.2.2 b k := by
  rw [quad_jet,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    vacuum_momentum,massJet_momentum,mul_zero,add_zero]

def quadBand (l : ℝ) (d : ChartState) (b : Band) : ℝ :=
  (l + lapWeight b) * bandSquare d.2.1 b + inertia d.1 * bandSquare d.2.2 b

theorem quadBand_nonneg (hl : 0 ≤ l) (d : ChartState) (b : Band) : 0 ≤ quadBand l d b :=
  add_nonneg (mul_nonneg (add_nonneg hl (lap_nonneg b)) (bandSquare_pos _ _))
    (mul_nonneg (inertia_pos _).le (bandSquare_pos _ _))

private theorem band_read_sq (t : ℝ) (x : Coord) (b : Band) :
    (|2*t*bandRead x b 0| + |2*t*bandRead x b 1|)^2 ≤ 8*t^2 * bandSquare x b := by
  refine add_sq_le.trans_eq ?_
  rw [sq_abs,sq_abs,bandSquare]
  ring

theorem quad_weight (hl : 0 ≤ l) (hu : l ≤ 1) {d : ChartState} (hd : d ∈ domain s a)
    (b : Band) :
    Pair.weightedSquare (energyJet (quad l) (weaken d)) b ≤
      8 * (2 + timeBudget s a) * bandFreq b ^ 2 * quadBand l d b := by
  have hx : posBand (energyJet (quad l) (weaken d)) b ^ 2 ≤
      8*(l+lapWeight b)^2 * bandSquare d.2.1 b := by
    simp only [posBand,quad_position]
    exact band_read_sq _ _ _
  have hp : momBand (energyJet (quad l) (weaken d)) b ^ 2 ≤
      8*inertia d.1^2 * bandSquare d.2.2 b := by
    simp only [momBand,quad_momentum]
    exact band_read_sq _ _ _
  have ht := timeBudget_pos s a
  have hw : l + lapWeight b ≤ (2 + timeBudget s a) * bandFreq b^2 :=
    ((add_le_add_right hu _).trans (lap_bound b)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht.le) (sq_nonneg _))
  have hi : inertia d.1 ≤ 2 + timeBudget s a :=
    (inertia_bounds hd).1.trans (le_add_of_nonneg_left zero_le_two)
  unfold Pair.weightedSquare quadBand
  rw [mul_add]
  refine add_le_add (hx.trans ?_) ((mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_)
  · linarith only [mul_le_mul_of_nonneg_right hw
      (mul_nonneg (add_nonneg hl (lap_nonneg b)) (bandSquare_pos d.2.1 b))]
  · linarith only [mul_le_mul_of_nonneg_right hi
      (mul_nonneg (sq_nonneg (bandFreq b))
        (mul_nonneg (inertia_pos d.1).le (bandSquare_pos d.2.2 b)))]

#print axioms quad_jet
#print axioms quad_weight
end ADM.Quantum.Osgood.Quadratic
