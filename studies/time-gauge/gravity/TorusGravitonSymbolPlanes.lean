import TorusGravitonSymbolIncrement

/-! # Physical standing-plane coordinates and the two-dimensional radial clip -/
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

def positions (β : ScaleTT.Frame) (i : Site) (z : Labels) : Plane :=
  fun j => β.unit / β.width i * (if j = 0 then (sumLabel z i).re else (diffLabel z i).im)

def momenta (β : ScaleTT.Frame) (i : Site) (z : Labels) : Plane :=
  fun j => β.unit * β.width i * (if j = 0 then (sumLabel z i).im else -(diffLabel z i).re)

theorem pos_square (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) :
    bandSquare (phasePoint β ρ w t z).2.1 (.inr i) = sqLength (compress a i (positions β i z)) := by
  have h (k : Fin 2) : bandRead (phasePoint β ρ w t z).2.1 (.inr i) k =
      compress a i (positions β i z) k := denormalize _ _ _ _
  rw [bandSquare,h,h,sqLength]

theorem mom_square (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) :
    bandSquare (phasePoint β ρ w t z).2.2 (.inr i) = sqLength (compress a i (momenta β i z)) := by
  have h (k : Fin 2) : bandRead (phasePoint β ρ w t z).2.2 (.inr i) k =
      compress a i (momenta β i z) k := denormalize _ _ _ _
  rw [bandSquare,h,h,sqLength]

def radius (v : Plane) := Real.sqrt (sqLength v)

theorem radius_nn (v : Plane) : 0 ≤ radius v := Real.sqrt_nonneg _

theorem radius_sq (v : Plane) : radius v ^ 2 = sqLength v :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem compress_sq (a : ℝ) (i : Site) (v : Plane) :
    sqLength (compress a i v) = (single (a*envelope (idx i 0)) (radius v))^2 := by
  have he : sqLength (normalize i v)/a^2 = sqLength v / (a*envelope (idx i 0))^2 := by
    simp only [TorusAtlas.Clip.normalize,sqLength]
    ring
  rw [compress,he,single,TorusAtlas.Clip.radial,radius_sq,mul_pow _ (radius v),radius_sq]
  simp only [sqLength,Pi.smul_apply,smul_eq_mul,mul_pow,mul_add]

theorem compress_le (a : ℝ) (i : Site) (v : Plane) : sqLength (compress a i v) ≤ sqLength v := by
  rw [compress_sq,← radius_sq v]
  exact sq_le_sq.mpr (TorusAtlas.Clip.contract _ _ _)

theorem compress_error (ha : 0 < a) (i : Site) (v : Plane) :
    |sqLength (compress a i v) - sqLength v| ≤
      (2/(a*envelope (idx i 0)))^((1:ℝ)/4) * radius v ^ ((9:ℝ)/4) := by
  have h := Noise.square_clip (mul_pos ha (envelope_pos (idx i 0))) (radius v)
  rw [radius_sq,abs_of_nonneg (radius_nn _)] at h
  rw [compress_sq]
  exact h

#print axioms pos_square
#print axioms mom_square
#print axioms compress_sq
#print axioms compress_le
#print axioms compress_error

end ADM.Quantum.Osgood.Pair
