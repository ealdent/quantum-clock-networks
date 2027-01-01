import TorusQuadraticBridgeTail
import TorusQuadraticBridgeFlow
import TorusQuadraticTaylor

/-! The full nonlinear symbol and the independent finite comparison symbol. -/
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

def tailBound (s a : ℝ) := (2 + timeBudget s a) * tailTotal a

theorem tailBound_nonneg (s a : ℝ) : 0 ≤ tailBound s a :=
  mul_nonneg (add_nonneg (by norm_num) (timeBudget_pos _ _).le) (tailTotal_nn _)

theorem cut_cost (L : ℝ) {d : ChartState} (hd : d ∈ domain s a) (hl : 0 ≤ l) (hu : l ≤ 1) :
    quad l (weaken d) - quad l (weaken (cutoff (modes L) d)) ∈
      Icc 0 (tailBound s a * exp (-L)) := by
  have hq := tail_mass L (x:=d.2.1) (domain_iff.mp hd).2.1.2
  have hp := tail_mass L (x:=d.2.2) (domain_iff.mp hd).2.2.2
  have hs := tail_stiffness L (x:=d.2.1) (domain_iff.mp hd).2.1.2
  have hx := mul_le_mul hu hq.2 hq.1 zero_le_one
  have hy := mul_le_mul (inertia_bounds hd).1 hp.2 hp.1 (timeBudget_pos _ _).le
  change _ - (stiffness (weakCoord (trim L d.2.1)) + l * physicalMass (weakCoord (trim L d.2.1)) +
    inertia d.1 * physicalMass (weakCoord (trim L d.2.2))) ∈ _
  rw [quad_eval,tailBound]
  exact ⟨by linarith only [hs.1,mul_nonneg hl hq.1,mul_nonneg (inertia_pos d.1).le hp.1],
    by linarith only [hs.2,hx,hy]⟩

theorem cut_bounds (L : ℝ) {d : ChartState} (hd : d ∈ domain s a) (hl : 0 ≤ l) (hu : l ≤ 1) :
    let E := vacuumEnergy (weaken d)
    let W := quad l (weaken (cutoff (modes L) d))
    |W| ≤ E ∧ l * E ≤ W + tailBound s a * exp (-L) ∧
    |quad 0 (weaken d) - W| ≤ l * E + tailBound s a * exp (-L) := by
  dsimp only
  have hc := cut_cost L hd hl hu
  have ha : quad l (weaken d) ≤ vacuumEnergy (weaken d) := by
    rw [quad_eval,vacuumEnergy_eval]
    linarith only [mul_le_mul_of_nonneg_right hu (physicalMass_pos d.2.1)]
  have hb : l * vacuumEnergy (weaken d) ≤ quad l (weaken d) := by
    rw [quad_eval,vacuumEnergy_eval]
    linarith only [mul_le_mul_of_nonneg_right hu (stiffness_pos d.2.1),
      mul_le_mul_of_nonneg_right hu (mul_nonneg (inertia_pos d.1).le (physicalMass_pos d.2.2))]
  have hf : |quad 0 (weaken d) - quad l (weaken d)| ≤ l * vacuumEnergy (weaken d) := by
    rw [quad_eval,quad_eval,vacuumEnergy_eval,zero_mul,add_zero,abs_le]
    constructor <;> linarith only [mul_nonneg hl (stiffness_pos d.2.1),
      mul_nonneg hl (physicalMass_pos d.2.1),mul_nonneg hl
        (mul_nonneg (inertia_pos d.1).le (physicalMass_pos d.2.2))]
  rw [abs_of_nonneg (quad_pos hl _)]
  exact ⟨(sub_nonneg.mp hc.1).trans ha,by linarith only [hb,hc.2],
    (abs_sub_le _ (quad l (weaken d)) _).trans
      (add_le_add hf (by rw [abs_of_nonneg hc.1]; exact hc.2))⟩

theorem symbol_bound (w : Window u a) :
    ∃ C > (0:ℝ), ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (L l t : ℝ),
      0 ≤ l → l ≤ 1 → |t| ≤ a → ∀ z : Labels,
      let E := (meter β ρ w t).value z
      |(clockK β ρ w t).value z - (driver β ρ w (modes L) l t).value z| ≤
        C * (E ^ ((9:ℝ)/8) + l*E + exp (-L)) := by
  obtain ⟨J,hJ,h⟩ := taylor w
  let H := exp (s+a) / |c|
  have hH : 0 ≤ H := div_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hT := tailBound_nonneg s a
  let C := J + H * (1 + tailBound s a)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro β ρ L l t hl hu ht z
  dsimp only
  rw [Noise.clock_value β ρ w ht,driver_value,Noise.meter_value,Noise.energy]
  let d := Noise.phasePoint β ρ w t z
  have hd := Noise.point_mem β ρ w ht z
  have hd' : d.1 = s+t := rfl
  have hf : |-exp (s+t) / c| ≤ H := by
    rw [abs_div,abs_neg,abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).2]))
      (abs_nonneg _)
  have hk := h d hd
  rw [hd'] at hk
  refine (abs_sub_le _ ((-exp (s+t) / c) * quad 0 (weaken d)) _).trans ?_
  rw [← mul_sub,abs_mul]
  refine (add_le_add hk (mul_le_mul hf (cut_bounds L hd hl hu).2.2 (abs_nonneg _) hH)).trans ?_
  have he := vacuumEnergy_pos d
  have h1 : J ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
  have h2 : H ≤ C := by unfold C; nlinarith only [hJ,mul_nonneg hH hT]
  have h3 : H * tailBound s a ≤ C := by unfold C; linarith only [hJ,hH]
  rw [mul_add H,mul_add C,mul_add C,mul_assoc H (tailBound s a) (exp (-L)) |>.symm]
  exact (le_trans (le_of_eq (add_assoc _ _ _).symm) (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg he _))
      (mul_le_mul_of_nonneg_right h2 (mul_nonneg hl he)))
    (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)))

#print axioms cut_cost
#print axioms cut_bounds
#print axioms symbol_bound
end ADM.Quantum.Osgood.Quadratic
