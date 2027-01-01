import TorusQuadraticCoreForm

/-! For finitely many active modes all physical clipping radii are strictly
positive. This permits a fourth-power estimate with one full power of hbar
remaining after division by hbar. -/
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

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}

open TorusAtlas.Clip (compress single sqLength Plane)
open Pair (positions momenta radius radius_sq compress_sq left right width)

def fourthPair (i : Site) (z : Labels) : ℝ :=
  ‖z (left i)‖^4 + ‖z (right i)‖^4

private theorem clip_four (ha : 0 < a) (i : Site) (v : Plane) :
    |sqLength (compress a i v) - sqLength v| ≤
      (4 / (a * envelope (idx i 0))^2) * (sqLength v)^2 := by
  let d := a * envelope (idx i 0)
  have hd : 0 < d := mul_pos ha (envelope_pos _)
  rw [compress_sq, ← radius_sq v]
  change |(single d (radius v))^2 - (radius v)^2| ≤ 4 / d^2 * ((radius v)^2)^2
  rcases le_or_gt ((radius v)^2) (d^2/4) with h|h
  · rw [single,TorusAtlas.Clip.identity_on hd h,sub_self,abs_zero]
    positivity
  have hc : (single d (radius v))^2 ≤ (radius v)^2 :=
    sq_le_sq.mpr (TorusAtlas.Clip.contract _ _ _)
  rw [abs_of_nonpos (sub_nonpos.mpr hc), div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg (radius v)),
    mul_nonneg (sq_nonneg (single d (radius v))) (sq_nonneg d)]

private theorem pair_abs (z y : ℂ) :
    |2 * (z*y).re| ≤ ‖z‖^2 + ‖y‖^2 := by
  have h := Complex.abs_re_le_norm (z*y)
  rw [norm_mul] at h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [h,sq_nonneg (‖z‖ - ‖y‖)]

private theorem sum_square {x y b : ℝ} (h : |b| ≤ x^2 + y^2) :
    (x^2 + y^2 + b)^2 ≤ 8 * (x^4 + y^4) := by
  have hp := abs_le.mp h
  calc
    _ ≤ (2 * (x^2+y^2))^2 := by
      apply pow_le_pow_left₀ <;> linarith
    _ ≤ _ := by nlinarith [sq_nonneg (x^2-y^2)]

def clipSlope (a : ℝ) (i : Site) (b : ℝ) :=
  (4 / (a * envelope (idx i 0))^2) * (8 * (b^2)^2)

private theorem plane_four (ha : 0 < a) (i : Site) (z : Labels)
    (v : Plane) (b e : ℝ) (he : |e| ≤ ‖z (left i)‖^2 + ‖z (right i)‖^2)
    (hv : sqLength v = (β.unit * b)^2 * (‖z (left i)‖^2 + ‖z (right i)‖^2 + e)) :
    |sqLength (compress a i v) - sqLength v| ≤
      clipSlope a i b * β.hbar^2 * fourthPair i z := by
  refine (clip_four ha i v).trans ?_
  rw [hv,mul_pow ((β.unit*b)^2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_square he) (sq_nonneg _))
    (by positivity : 0 ≤ 4 / (a * envelope (idx i 0))^2)).trans_eq ?_
  unfold clipSlope ScaleTT.Frame.hbar fourthPair
  ring

theorem pos_four (hm : Pair.Matched s β) (ha : 0 < a) (i : Site) (z : Labels) :
    |sqLength (compress a i (positions β i z)) - sqLength (positions β i z)| ≤
      clipSlope a i (width s i)⁻¹ * β.hbar^2 * fourthPair i z := by
  refine plane_four ha i z _ _ _ (pair_abs _ _) ?_
  rw [Pair.positions_eq,hm i,div_eq_mul_inv]

theorem mom_four (hm : Pair.Matched s β) (ha : 0 < a) (i : Site) (z : Labels) :
    |sqLength (compress a i (momenta β i z)) - sqLength (momenta β i z)| ≤
      clipSlope a i (width s i) * β.hbar^2 * fourthPair i z := by
  refine plane_four ha i z _ _ (-(2 * (z (left i) * z (right i)).re)) ?_ ?_
  · rw [abs_neg]; exact pair_abs _ _
  rw [Pair.momenta_eq,hm i,sub_eq_add_neg]

#print axioms pos_four
#print axioms mom_four
end ADM.Quantum.Osgood.Quadratic
