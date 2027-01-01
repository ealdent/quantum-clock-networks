import TorusCanonicalSwitchHistory
import TorusReadBalanced
import TorusGravitonSequenceReadout
/-! # A three-outcome finite witness of residual variance -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open Pair.Sample (prob loss loss_eq raw_range signal measurement)
open Pair (timeMeter)

def three (h : ℝ) : Fin 3 → End := measurement (timeMeter h) 2

theorem three_valid (h : ℝ) : IsPOVM (three h) :=
  Pair.Sample.povm (Pair.reader_sa _) (Pair.reader_norm _) _

def gap (K : End) (x y : ↥neutral) :=
  ∑ j : Fin 3, |prob K 2 x j - prob K 2 y j|

theorem contrast {K : End} (hs : IsSelfAdjoint K) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hr : |r| ≤ 1) :
    ‖K x - (r:ℂ) • x‖^2 - ‖K y - (r:ℂ) • y‖^2 ≤ 5 * gap K x y := by
  let f := fun j : Fin 3 => (Pair.Sample.raw 2 j - r)^2 + (Pair.Sample.raw 2 j)^2
  have hf (j : Fin 3) : 0 ≤ f j ∧ f j ≤ 5 := by
    have hj := raw_range (show 0 < 2 by decide) j
    have hk : |Pair.Sample.raw 2 j-r| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [hr,hj])
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hj 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at h1 h2
    exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),by unfold f;linarith only [h1,h2]⟩
  have hi (v : ↥neutral) : ∑ j : Fin 3, f j * prob K 2 v j =
      ‖K v - (r:ℂ) • v‖^2 + ‖v‖^2 := by
    have hid : ∑ j : Fin 3, f j * prob K 2 v j = loss K 2 v r + loss K 2 v 0 := by
      simp only [f,loss,sub_zero,add_mul,Finset.sum_add_distrib]
    rw [hid,loss_eq hs (by decide),loss_eq hs (by decide)]
    simp only [Complex.ofReal_zero,zero_smul,sub_zero,Nat.cast_ofNat]
    ring
  have hd : ‖K x - (r:ℂ) • x‖^2 - ‖K y - (r:ℂ) • y‖^2 =
      ∑ j : Fin 3, f j * (prob K 2 x j - prob K 2 y j) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,hi,hx,hy]
    ring
  rw [hd,gap,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hf i).1).trans
    (mul_le_mul_of_nonneg_right (hf i).2 (abs_nonneg _))

/-- A vacuum fraction of one half forces a nonzero residual against
*every* scalar, including the best-fit intermediate time. -/
theorem half_gap (hx : ‖x‖ = 1) (hm : ‖⟪vacuum,x⟫_ℂ‖^2 = 1/2) (t r : ℝ) :
    |t|/2 ≤ ‖(t:ℂ) • effect vacuum x - (r:ℂ) • x‖ := by
  have he : (⟪effect vacuum x,x⟫_ℂ).re = 1/2 := by
    rw [← Complex.conj_re (⟪_,_⟫_ℂ),inner_conj_symm,TorusRead.expectation,TorusRead.probability,Complex.ofReal_re,hm]
  have hh := norm_sub_sq (𝕜:=ℂ) ((t:ℂ) • effect vacuum x) ((r:ℂ) • x)
  change _ = _ - 2 * (⟪(t:ℂ) • effect vacuum x,(r:ℂ) • x⟫_ℂ).re + _ at hh
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,he,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,hx,effect_apply,norm_smul,vacuum_unit,
    mul_one,mul_one,mul_pow,sq_abs,sq_abs,hm] at hh
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [div_pow,sq_abs,effect_apply]
  linarith only [hh,sq_nonneg (r-t/2)]

#print axioms three_valid
#print axioms contrast
#print axioms half_gap

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
