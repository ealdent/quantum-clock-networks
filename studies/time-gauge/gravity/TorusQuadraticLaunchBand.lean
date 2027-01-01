import TorusGravitonSymbolMatch
import TorusQuadraticLaunchModes
/-! Matched raw widths cancel the cross term of a traveling pair at launch. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open Real (exp)
open LatticeCharge (Site idx)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TensorForm (Index K K_pos K_ge_one)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff keep keep_apply)
open TorusAtlas.Clip (Window domain data rawQ rawP sqLength)
open AntiWick.Infinite (embed)
open AntiWick.Infinite.Packet (Labels)
open Noise (phasePoint)
variable {a s c L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}

private theorem raw_pair (hm : Pair.Matched s β) (i : Site) (z : Labels) :
    siteFreq i ^ 2 * sqLength (Pair.positions β i z) +
    inertia s * sqLength (Pair.momenta β i z) =
    4 / exp (2*s) * β.hbar * siteFreq i *
      (‖z (.inr (i,true))‖^2 + ‖z (.inr (i,false))‖^2) := by
  have hk := siteFreq_pos i
  have he : exp (-4*s) = (exp (2*s) ^ 2)⁻¹ := by
    rw [show -4*s = -(2*s+2*s) by ring,Real.exp_neg,Real.exp_add,sq]
  rw [Pair.positions_eq,Pair.momenta_eq,inertia,he,div_pow,mul_pow β.unit,
    Pair.width_sq hm i,ScaleTT.Frame.hbar]
  unfold Pair.left Pair.right
  field_simp
  ring

theorem launch_band (hm : Pair.Matched s β) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (z : Labels) :
    let d := phasePoint β ρ w 0 z
    (1 + siteFreq i ^ 2) * bandSquare d.2.1 (.inr i) +
      inertia s * bandSquare d.2.2 (.inr i) ≤
    8 / exp (2*s) * β.hbar * siteFreq i *
      (‖z (.inr (i,true))‖^2 + ‖z (.inr (i,false))‖^2) := by
  dsimp only
  have hx := bandSquare_pos (phasePoint β ρ w 0 z).2.1 (.inr i)
  have hy := bandSquare_pos (phasePoint β ρ w 0 z).2.2 (.inr i)
  have hu := (Pair.pos_square β ρ w i 0 z).trans_le (Pair.compress_le a i _)
  have hv := (Pair.mom_square β ρ w i 0 z).trans_le (Pair.compress_le a i _)
  have hK : 1 ≤ siteFreq i ^ 2 := one_le_pow₀ (K_ge_one _)
  rw [show 8 / exp (2*s) = 2 * (4 / exp (2*s)) by ring]
  linarith only [raw_pair hm i z, mul_le_mul_of_nonneg_left hu (sq_nonneg (siteFreq i)),
    mul_le_mul_of_nonneg_left hv (inertia_pos s).le,
    mul_le_mul_of_nonneg_right hK hx, mul_nonneg (inertia_pos s).le hy]

def shearPrice (s : ℝ) (ρ : TorusQuantum.Width) :=
  (Real.sqrt 2 / ρ.val)^2 + inertia s * (Real.sqrt 2 * ρ.val)^2

theorem shearPrice_nn (s : ℝ) (ρ : TorusQuantum.Width) : 0 ≤ shearPrice s ρ :=
  add_nonneg (sq_nonneg _) (mul_nonneg (inertia_pos _).le (sq_nonneg _))

theorem launch_shear (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (g : Fin 5) (z : Labels) :
    let d := phasePoint β ρ w 0 z
    (d.2.1.1 g)^2 + inertia s * (d.2.2.1 g)^2 ≤
      shearPrice s ρ * β.hbar * ‖z (.inl g)‖^2 := by
  dsimp only
  have hx : |(phasePoint β ρ w 0 z).2.1.1 g| ≤
      |Real.sqrt 2 * β.unit / ρ.val| * ‖z (.inl g)‖ := by
    refine (show |(phasePoint β ρ w 0 z).2.1.1 g| ≤ |(rawQ β ρ β.unit z).1 g|
      from TorusAtlas.Clip.contract _ _ _).trans ?_
    rw [rawQ,abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hy : |(phasePoint β ρ w 0 z).2.2.1 g| ≤
      |Real.sqrt 2 * β.unit * ρ.val| * ‖z (.inl g)‖ := by
    refine (show |(phasePoint β ρ w 0 z).2.2.1 g| ≤ |(rawP β ρ β.unit z).1 g|
      from TorusAtlas.Clip.contract _ _ _).trans ?_
    rw [rawP,abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
  have hq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hp := pow_le_pow_left₀ (abs_nonneg _) hy 2
  simp only [mul_pow,sq_abs] at hq hp
  refine (add_le_add hq (mul_le_mul_of_nonneg_left hp (inertia_pos s).le)).trans_eq ?_
  rw [shearPrice,ScaleTT.Frame.hbar]
  ring

#print axioms launch_band
#print axioms launch_shear

end ADM.Quantum.Osgood.Quadratic
