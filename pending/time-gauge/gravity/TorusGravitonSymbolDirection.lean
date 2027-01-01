import TorusGravitonSymbolLine

/-! # Four real coefficients of the restored pair and its quadratic oscillator -/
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

def amplitude (i : Site) (d : ChartState) := Real.sqrt (pairSquare d (.inr i))

theorem amplitude_nonneg (i : Site) (d : ChartState) : 0 ≤ amplitude i d := Real.sqrt_nonneg _

theorem amplitude_sq (i : Site) (d : ChartState) : amplitude i d ^ 2 = pairSquare d (.inr i) :=
  Real.sq_sqrt (pairSquare_pos _ _)

theorem direction_eval (L : Differential) (i : Site) (d : ChartState) :
    L (direction i d) =
      (bandRead d.2.1 (.inr i) 0 * L (0,basisBand (.inr i) 0,0) +
       bandRead d.2.1 (.inr i) 1 * L (0,basisBand (.inr i) 1,0)) +
      (bandRead d.2.2 (.inr i) 0 * L (0,0,basisBand (.inr i) 0) +
       bandRead d.2.2 (.inr i) 1 * L (0,0,basisBand (.inr i) 1)) := by
  have hv : direction i d =
      (bandRead d.2.1 (.inr i) 0 • ((0,basisBand (.inr i) 0,0) : ChartState) +
       bandRead d.2.1 (.inr i) 1 • ((0,basisBand (.inr i) 1,0) : ChartState)) +
      (bandRead d.2.2 (.inr i) 0 • ((0,0,basisBand (.inr i) 0) : ChartState) +
       bandRead d.2.2 (.inr i) 1 • ((0,0,basisBand (.inr i) 1) : ChartState)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [direction,part,basisBand]
  rw [hv]
  simp only [map_add,map_smul,smul_eq_mul]

theorem direction_bound (L : Differential) (i : Site) (d : ChartState) :
    |L (direction i d)| ≤ magBand L (.inr i) * amplitude i d := by
  have h (x y r u : ℝ) (hs : x^2 + y^2 ≤ pairSquare d (.inr i)) :
      |x*r+y*u| ≤ (|r|+|u|) * amplitude i d := by
    have hx : |x| ≤ amplitude i d := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs
    have hy : |y| ≤ amplitude i d := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]; exact (le_add_of_nonneg_left (sq_nonneg _)).trans hs
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,mul_comm |x|,mul_comm |y|,add_mul]
    gcongr
  rw [direction_eval,magBand,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h _ _ _ _ ?_) (h _ _ _ _ ?_))
  · exact le_add_of_nonneg_right (bandSquare_pos _ _)
  · exact le_add_of_nonneg_left (bandSquare_pos _ _)

def quadratic (c r : ℝ) (i : Site) (q p : ℝ) :=
  (-4/c) * ((exp r * siteFreq i^2 / 4) * q + exp (-3*r) * p)

def oscillator (c : ℝ) (i : Site) (d : ChartState) :=
  quadratic c d.1 i (bandSquare d.2.1 (.inr i)) (bandSquare d.2.2 (.inr i))

theorem oscillator_line (c : ℝ) (i : Site) (d : ChartState) (t : ℝ) :
    oscillatorJet c (line i d t) (direction i d) = oscillator c i d * (2*t) := by
  rw [direction_eval]
  simp only [oscillator_position,oscillator_momentum,lapWeight,line,restore_read,
    speedFactor,oscillator,quadratic,bandSquare]
  ring

#print axioms direction_eval
#print axioms direction_bound
#print axioms oscillator_line

end ADM.Quantum.Osgood.Pair
