import TorusGravitonSymbolMatch

/-! # One uniform amplitude estimate for the selected pair, with arbitrary spectators -/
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

def peak (i : Site) (z : Labels) := max ‖z (left i)‖ ‖z (right i)‖

theorem peak_nn (i : Site) (z : Labels) : 0 ≤ peak i z := (norm_nonneg _).trans (le_max_left _ _)

def multiplier (s : ℝ) (i : Site) := 2 * ((width s i)⁻¹ + width s i)

theorem multiplier_pos (s : ℝ) (i : Site) : 0 < multiplier s i := by
  have := width_pos s i
  unfold multiplier
  positivity

theorem raw_bounds (x y : ℂ) :
    ‖x‖^2 + ‖y‖^2 + 2*(x*y).re ≤ 4*(max ‖x‖ ‖y‖)^2 ∧
    ‖x‖^2 + ‖y‖^2 - 2*(x*y).re ≤ 4*(max ‖x‖ ‖y‖)^2 := by
  let v := max ‖x‖ ‖y‖
  have hx : ‖x‖ ≤ v := le_max_left _ _
  have hy : ‖y‖ ≤ v := le_max_right _ _
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hu : |(x*y).re| ≤ v^2 := by
    rw [sq]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hu
  change _ ≤ 4*v^2 ∧ _ ≤ 4*v^2
  constructor <;> linarith

theorem raw_size (hm : Matched s β) (i : Site) (z : Labels) :
    sqLength (positions β i z) + sqLength (momenta β i z) ≤
      (multiplier s i * (β.unit * peak i z))^2 := by
  have he := raw_bounds (z (left i)) (z (right i))
  rw [positions_eq,momenta_eq,hm i]
  refine (add_le_add (mul_le_mul_of_nonneg_left he.1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left he.2 (sq_nonneg _))).trans ?_
  have h := width_pos s i
  have hq : 0 ≤ 8 * (β.unit * peak i z)^2 * width s i * (width s i)⁻¹ := by positivity
  refine le_trans (le_add_of_nonneg_right hq) ?_
  unfold peak multiplier
  exact le_of_eq (by ring)

theorem raw_radii (hm : Matched s β) (i : Site) (z : Labels) :
    radius (positions β i z) ≤ multiplier s i * (β.unit * peak i z) ∧
    radius (momenta β i z) ≤ multiplier s i * (β.unit * peak i z) := by
  have hp := β.positive
  have hw := multiplier_pos s i
  have hx := peak_nn i z
  have h := raw_size hm i z
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq]
    exact (le_add_of_nonneg_right (show 0 ≤ sqLength (momenta β i z) from
      add_nonneg (sq_nonneg _) (sq_nonneg _))).trans h
  · apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq]
    exact (le_add_of_nonneg_left (show 0 ≤ sqLength (positions β i z) from
      add_nonneg (sq_nonneg _) (sq_nonneg _))).trans h

theorem amplitude_bound (hm : Matched s β) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) :
    amplitude i (phasePoint β ρ w t z) ≤ multiplier s i * (β.unit * peak i z) := by
  have hp := β.positive
  have hw := multiplier_pos s i
  have hx := peak_nn i z
  apply le_of_sq_le_sq _ (by positivity)
  rw [amplitude_sq,pairSquare,pos_square,mom_square]
  exact (add_le_add (compress_le _ _ _) (compress_le _ _ _)).trans (raw_size hm i z)

#print axioms raw_bounds
#print axioms raw_size
#print axioms raw_radii
#print axioms amplitude_bound

end ADM.Quantum.Osgood.Pair
