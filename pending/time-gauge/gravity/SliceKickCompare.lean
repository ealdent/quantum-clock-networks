import SliceKickMix

/-! # Signed quantitative comparison on arbitrary physical contractions -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

def response (B : End) (x y : ↥neutral) : ℝ :=
  (⟪x,B y⟫_ℂ + ⟪y,B x⟫_ℂ).re

private theorem response_sub (B : End) (x y v : ↥neutral) :
    response B x (y-v) = response B x y - response B x v := by
  rw [response,response,response,map_sub,inner_sub_right,inner_sub_left]
  simp only [Complex.add_re,Complex.sub_re]
  ring

theorem response_bound {B : End} (hB : ‖B‖ ≤ 1) {x : ↥neutral} (hx : ‖x‖ = 1)
    (y : ↥neutral) : |response B x y| ≤ 2 * ‖y‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [two_mul]
  have hb (v : ↥neutral) : ‖B v‖ ≤ ‖v‖ := (B.le_of_opNorm_le hB v).trans_eq (one_mul _)
  exact add_le_add
    ((norm_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact hb _))
    ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans_eq (by rw [hx,mul_one])))

theorem response_phase (B Y : End) (hY : IsSelfAdjoint Y)
    (x : ↥neutral) (b : ℝ) :
    response B x ((Complex.I*(b:ℂ)) • Y x) =
      b * (⟪x,(Y*B-B*Y) x⟫_ℂ).im := by
  have hs : ⟪Y x,B x⟫_ℂ = ⟪x,Y (B x)⟫_ℂ := by
    simpa only [hY.adjoint_eq] using ContinuousLinearMap.adjoint_inner_left Y (B x) x
  rw [response,map_smul,inner_smul_right,inner_smul_left,hs,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_right,map_mul,Complex.conj_I,Complex.conj_ofReal]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.sub_im]
  ring

theorem response_error (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) {B : End} (hB : ‖B‖ ≤ 1) (r : ℝ) :
    let x := packet ρ j h r
    let Y := meter a ρ j h
    |response B x (variation ρ j h r) - a/h * (⟪x,(Y*B-B*Y) x⟫_ℂ).im| ≤
      2 * (price a ρ * Real.sqrt h) := by
  dsimp only
  rw [← response_phase B _ (hermitian a ρ j h),← response_sub]
  exact (response_bound hB (packet_norm _ _ _ _) _).trans
    (mul_le_mul_of_nonneg_left (generator_error ha ρ j hh r) (by norm_num))

theorem packet_expect_deriv (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (B : End) (r : ℝ) :
    HasDerivAt (fun u => (entry ρ j h p B u).re)
      (response B (packet ρ j h (r*p)) (variation ρ j h (r*p)) * p) r := by
  have hd := packet_deriv ρ j h (r*p)
  have hq := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (r*p) hd
  have hf := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (r*p) (hd.inner ℂ hq)
  have hg := hf.comp r ((hasDerivAt_id' r).mul_const p)
  rw [one_mul] at hg
  exact hg

def difference (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :=
  Osgood.expect B (packet ρ j h p) - Osgood.expect B vacuum

def gap (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :=
  |difference ρ j h p B|

def error (a : ℝ) (ρ : TorusQuantum.Width) (h p : ℝ) :=
  |p| * (2 * (price a ρ * Real.sqrt h))

/-- A single uniform mixture of kicks works for all choices of the observable. -/
theorem signed (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) (p : ℝ) {B : End} (hB : ‖B‖ ≤ 1) :
    let Y := meter a ρ j h
    |difference ρ j h p B - (a*p/h) * (mixture ρ j h p (Y*B-B*Y)).im| ≤
      error a ρ h p := by
  let Y := meter a ρ j h
  let Z := Y*B-B*Y
  let f (r : ℝ) := (entry ρ j h p B r).re - (a*p/h) * primitive ρ j h p Z r
  let g (r : ℝ) := response B (packet ρ j h (r*p)) (variation ρ j h (r*p)) * p -
      (a*p/h) * (entry ρ j h p Z r).im
  have hd (r : ℝ) : HasDerivAt f (g r) r :=
    (packet_expect_deriv ρ j h p B r).sub ((primitive_deriv ρ j h p Z r).const_mul _)
  obtain ⟨r,_,hr⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have he : f 1 - f 0 =
      difference ρ j h p B - (a*p/h) * (mixture ρ j h p Z).im := by
    simp only [f,entry,one_mul,zero_mul,packet_zero,primitive_zero,primitive_one,
      difference,Osgood.expect,mul_zero,sub_zero]
    ring
  rw [sub_zero,div_one,he] at hr
  change |difference ρ j h p B - (a*p/h)*(mixture ρ j h p Z).im| ≤ _
  rw [← hr,show g r = p * (response B (packet ρ j h (r*p)) (variation ρ j h (r*p)) -
      a/h * (entry ρ j h p Z r).im) by unfold g; ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (response_error ha ρ j hh hB (r*p)) (abs_nonneg _)

theorem compare (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) (p : ℝ) {B : End} (hB : ‖B‖ ≤ 1) :
    let Y := meter a ρ j h
    gap ρ j h p B ≤ a*|p|/h * ‖Y*B-B*Y‖ + error a ρ h p := by
  let Y := meter a ρ j h
  let Z := Y*B-B*Y
  have hs := signed ha ρ j hh p hB
  let d := difference ρ j h p B
  let u := (a*p/h) * (mixture ρ j h p Z).im
  have hg : |d| ≤ |u| + error a ρ h p := by
    simpa only [show u+(d-u) = d by ring] using
      ((abs_add_le u (d-u)).trans (add_le_add_left (show |d-u| ≤ error a ρ h p from hs) _))
  refine hg.trans (add_le_add_right ?_ _)
  unfold u
  rw [abs_mul,abs_div,abs_mul a,abs_of_pos ha,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (mixture_bound ρ j h p Z)) (by positivity)

#print axioms response_phase
#print axioms response_error
#print axioms packet_expect_deriv
#print axioms signed
#print axioms compare
end ADM.Slice.Kick
