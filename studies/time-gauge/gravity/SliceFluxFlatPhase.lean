import SliceFluxResponse
import SliceWeylProjector
import TorusAtlasProjectSine

/-! # The two quadratures of one signed ray on a horizontal slice -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff Real
open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_neg freq_pos freq_sq orthogonalPartner
  mean_product phase_quarter d_sine d_cosine)
open Quantum.LocalHessian (sine cosine sine_eval cosine_eval phase)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Flat

/-- Antisymmetric pair left by the twist after testing one output component. -/
def screen (s : ℝ) (m : Label) (g : R) : R :=
  avg (g * osc (flat s) (m,true)) • osc (flat s) (m,false) -
  avg (g * osc (flat s) (m,false)) • osc (flat s) (m,true)

theorem horizontal_cos (s : ℝ) (m : Label) :
    osc (flat s) (m,false) = cosine m.val.1 (-(freq m.val.1 * s)) := by
  apply eval_ext
  intro x
  simp only [osc,C_eval,arg,flat,map_smul,map_one,smul_eq_mul,mul_one,ν,offset,
    add_zero,cosine_eval]
  rw [← Real.cos_neg (freq _ * s - _)]
  congr 1
  ring

theorem horizontal_sin (s : ℝ) (m : Label) :
    osc (flat s) (m,true) = -sine m.val.1 (-(freq m.val.1 * s)) := by
  apply eval_ext
  intro x
  simp only [osc,C_eval,arg,flat,map_smul,map_one,smul_eq_mul,mul_one,ν,offset,
    map_neg,sine_eval]
  rw [← sub_eq_add_neg,Real.cos_sub_pi_div_two,← Real.sin_neg]
  congr 1
  ring

private theorem mul_neg_R (a b : R) : a * -b = -(a * b) := mul_neg a b
private theorem neg_mul_R (a b : R) : -a * b = -(a * b) := neg_mul a b

theorem screen_away (s : ℝ) (m : Label) (p : Lattice) (r : ℝ)
    (hd : m.val.1 ≠ p) (hn : m.val.1 ≠ -p) :
    screen s m (sine p r) = 0 := by
  have hp : p + m.val.1 ≠ 0 := fun h => hn (eq_neg_of_add_eq_zero_right h)
  simp only [screen,horizontal_cos,horizontal_sin,mul_neg_R,map_neg,← phase_quarter,
    mean_product,if_neg (sub_ne_zero.mpr hd.symm),if_neg hp,sub_zero,zero_div,
    neg_zero,zero_smul]

theorem screen_same (s : ℝ) (m : Label) (r : ℝ) :
    screen s m (sine m.val.1 r) = (-(1/2:ℝ)) • cosine m.val.1 r := by
  let p := m.val.1
  have hp : p + p ≠ 0 := by
    intro h
    apply m.property
    funext i
    have e : p i + p i = 0 := congrFun h i
    change p i = 0
    omega
  let b := -(freq p * s)
  rw [screen,horizontal_sin,horizontal_cos,mul_neg_R,map_neg,mean_product,
    sub_self,if_pos rfl,if_neg hp,sub_zero,← phase_quarter,mean_product,
    sub_self,if_pos rfl,if_neg hp,sub_zero,phase_quarter]
  rw [show r - (b + π/2) = r - b - π/2 by ring, Real.cos_sub_pi_div_two]
  apply eval_ext
  intro x
  simp only [map_sub,map_smul,smul_eq_mul,map_neg,cosine_eval,sine_eval]
  have e := Real.cos_add (phase p x + b) (r-b)
  rw [show phase p x + b + (r-b) = phase p x + r by ring] at e
  rw [e]
  ring

theorem screen_opposite (s : ℝ) (m : Label) (r : ℝ) :
    screen s m (sine (-m.val.1) r) = (1/2:ℝ) • cosine (-m.val.1) r := by
  have e : cosine (-m.val.1) r = cosine m.val.1 (-r) := by
    apply eval_ext
    intro x
    have hn : phase (-m.val.1) x = -phase m.val.1 x := by
      simp [phase,Finset.sum_neg_distrib]
    rw [cosine_eval,cosine_eval,hn,← Real.cos_neg (phase m.val.1 x + -r)]
    congr 1
    ring
  rw [TorusAtlas.Project.reversed_phase,neg_neg,e]
  have en (g : R) : screen s m (-g) = -screen s m g := by
    simp only [screen,neg_mul_R,map_neg,neg_smul,neg_sub_neg,neg_sub]
  rw [en,screen_same,neg_smul,neg_neg]

#print axioms horizontal_cos
#print axioms horizontal_sin
#print axioms screen_away
#print axioms screen_same
#print axioms screen_opposite
end Flat
end ADM.Slice.GraphFlux
