import TorusGravitonSymbolClip

/-! # Combining the geometric and radial estimates before taking fourth moments -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
open TorusAtlas.Clip (normalize compress denormalize single)

def increase (s a c : ℝ) (i : Site) (C : ℝ) :=
  C * multiplier s i ^ ((9:ℝ)/4) + clipCost s a c i

def interaction (s a : ℝ) (i : Site) (C : ℝ) :=
  C * timeBudget s a ^ ((5:ℝ)/8) * multiplier s i

theorem increase_nn (s c : ℝ) (i : Site) (ha : 0 < a) (hC : 0 ≤ C) :
    0 ≤ increase s a c i C := by
  have := multiplier_pos s i
  exact add_nonneg (by positivity) (clipCost_nn s c ha i)

theorem interaction_nn (s a : ℝ) (i : Site) (hC : 0 ≤ C) :
    0 ≤ interaction s a i C := by
  have := multiplier_pos s i
  have := timeBudget_pos s a
  unfold interaction
  positivity

theorem perturbation_bound (hm : Matched s β) (ρ : TorusQuantum.Width)
    (w : Window u a) (i : Site) (ht : |t| ≤ a) (z : Labels) (hC : 0 ≤ C) :
    C * sizeTT (phasePoint β ρ w t z) ^ ((5:ℝ)/4) * amplitude i (phasePoint β ρ w t z) +
      clipCost s a c i * (β.unit * peak i z)^((9:ℝ)/4) ≤
      increase s a c i C * (β.unit * peak i z)^((9:ℝ)/4) +
      interaction s a i C * (β.unit * peak i z * spectator β ρ w i t z ^ ((5:ℝ)/8)) := by
  let d := phasePoint β ρ w t z
  let m := β.unit * peak i z
  have hn : 0 ≤ m := mul_nonneg β.positive.le (peak_nn _ _)
  have hd : d ∈ domain s a := Noise.point_mem β ρ w ht z
  have hE := spectator_nonnegative β ρ w i t z
  have he := timeBudget_pos s a
  have hg := multiplier_pos s i
  have hv := amplitude_bound hm ρ w i t z
  have hs : sizeTT d ^ ((5:ℝ)/4) ≤ (timeBudget s a * spectator β ρ w i t z)^((5:ℝ)/8) +
      (multiplier s i * m)^((5:ℝ)/4) := by
    rw [spectator,energy,point_freeze]
    exact (mass_power hd i).trans (add_le_add le_rfl
      (Real.rpow_le_rpow (amplitude_nonneg _ _) hv (by norm_num)))
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hs hC)
    hv (amplitude_nonneg _ _) (by positivity)) le_rfl).trans_eq ?_
  rw [Real.mul_rpow he.le hE,Real.mul_rpow hg.le hn,increase,interaction,
    show (9:ℝ)/4 = 1 + (5:ℝ)/4 by norm_num,
    Real.rpow_one_add' hg.le (by norm_num),Real.rpow_one_add' hn (by norm_num)]
  unfold m
  ring

def fluctuation (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) :=
  (clockK β ρ w t).value z - (clockK β ρ w t).value (erase i z) -
    β.hbar * form (gain s c i) t (z (left i)) (z (right i))

theorem precise (w : Window u a) (ρ : TorusQuantum.Width) (i : Site) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
      |fluctuation β ρ w i t z| ≤ C *
        ((β.unit * peak i z)^((9:ℝ)/4) +
          β.unit * peak i z * spectator β ρ w i t z ^ ((5:ℝ)/8)) := by
  obtain ⟨M,hM,h⟩ := increment w
  have ha := increase_nn s c i w.pos hM
  have hf := interaction_nn s a i hM
  refine ⟨_,add_nonneg ha hf,fun β hm t ht z => ?_⟩
  let d := phasePoint β ρ w t z
  have hd := Noise.point_mem β ρ w ht z
  have hx := h i d hd
  have hy := clip_error hm ρ w i ht z
  rw [fluctuation,Noise.clock_value β ρ w ht,Noise.clock_value β ρ w ht,point_freeze]
  refine (abs_sub_le _ (oscillator c i d) _).trans
    (((add_le_add hx hy).trans (perturbation_bound hm ρ w i ht z hM)).trans ?_)
  have hβ := β.positive
  have hz := peak_nn i z
  have hE := spectator_nonnegative β ρ w i t z
  rw [mul_add (increase _ _ _ _ _ + interaction _ _ _ _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hf) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (by positivity))

#print axioms perturbation_bound
#print axioms precise

end ADM.Quantum.Osgood.Pair
