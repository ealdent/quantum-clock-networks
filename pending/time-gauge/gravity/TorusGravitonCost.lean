import TorusGravitonVacuum
import TorusGravitonSymbol

/-! # An affine spectator bound at the propagated energy scale -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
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
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open Noise (meter meter_value times times_mean)
open MeasureTheory
open AntiWick.Infinite (operator_const)
variable {C D : ℝ}

theorem young {d : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (hd : 0 ≤ d) :
    m ^ ((9:ℝ)/4) + m * d ^ ((5:ℝ)/8) ≤
      (m ^ 2 * m ^ ((1:ℝ)/8)) * (2 + d / m ^ ((9:ℝ)/5)) := by
  let x := d / m ^ ((9:ℝ)/5)
  have hx : 0 ≤ x := by unfold x; positivity
  have hq : x ^ ((5:ℝ)/8) ≤ 1 + x := by
    rcases le_total x 1 with h|h
    · exact (Real.rpow_le_one hx h (by norm_num)).trans (le_add_of_nonneg_right hx)
    exact (Real.rpow_le_self_of_one_le h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
  have eq : m * d ^ ((5:ℝ)/8) = m ^ ((17:ℝ)/8) * x ^ ((5:ℝ)/8) := by
    unfold x
    rw [Real.div_rpow hd (by positivity),← Real.rpow_mul hm.le,
      show (17:ℝ)/8 = 1 + 9/5 * (5/8) by norm_num,Real.rpow_add hm,
      Real.rpow_one,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [eq]
  have h1 := Real.rpow_le_rpow_of_exponent_ge hm hm' (by norm_num : (17:ℝ)/8 ≤ 9/4)
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left hq (by positivity :
    0 ≤ m ^ ((17:ℝ)/8)))).trans_eq ?_
  rw [show (17:ℝ)/8 = ↑(2:ℕ)+1/8 by norm_num,Real.rpow_add hm,Real.rpow_natCast]
  unfold x
  ring

def normalized (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (i : Site) (t : ℝ) : Probe AllMode where
  value z := 2 + spectator β ρ w i t z / β.unit ^ ((9:ℝ)/5)
  measurable := by
    have he : Measurable (erase i) := by
      have hu (j : AllMode) : Measurable (fun z : Labels => Function.update z j 0) :=
        (measurable_update' (a:=j) (X:=fun _ => ℂ)).comp (measurable_id.prodMk measurable_const)
      exact (hu (right i)).comp (hu (left i))
    have hf := (meter β ρ w t).measurable.comp he
    change Measurable (fun z => (meter β ρ w t).value (erase i z)) at hf
    simp only [meter_value] at hf
    exact measurable_const.add (hf.div_const _)
  cap := 2 + (meter β ρ w t).cap / β.unit ^ ((9:ℝ)/5)
  bounded z := by
    have h0 := β.positive
    have hp := spectator_nonnegative β ρ w i t z
    have h := (meter β ρ w t).bounded (erase i z)
    rw [meter_value] at h
    change |spectator β ρ w i t z| ≤ _ at h
    rw [abs_of_nonneg hp] at h
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))

def cost (C : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (i : Site) (t : ℝ) : Probe AllMode :=
  times (C * (β.hbar * β.unit ^ ((1:ℝ)/8))) (normalized β ρ w i t)

theorem cost_pos (hc : 0 ≤ C) (z : Labels) : 0 ≤ (cost C β ρ w i t).value z := by
  have h0 := β.positive
  have hp := spectator_nonnegative β ρ w i t z
  have h := β.hbar_pos
  simp only [cost,times,normalized]
  positivity

#print axioms young
#print axioms cost_pos

end ADM.Quantum.Osgood.Pair
