import TorusCanonicalWordCatalog
/-! # The signal has a quantitative dependence on the programmed detector -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


local notation "sens" => ADM.Quantum.Osgood.Quadratic.Canonical.Surface.sensitivity
variable {b' : Trial} {W : Built P h n b} {Z : Built P h n b'}

/-- Distance between the programmed detector tables, weighted by the existing
    finite-sector norm estimate and the detector command normalization. -/
def price (W : Built P h n b) (Z : Built P h n b') :=
  sens P h n * ‖values P h W.A - values P h Z.A‖ / 16

theorem path_change (hi : b.index = b'.index) (hb : W.B = Z.B) (l : Word)
    {x : ↥neutral} (hx : ‖x‖ = 1) :
    ‖path W l x - path Z l x‖ ≤ price W Z * l.travelA := by
  induction l with
  | nil => simp [path,Word.travelA]
  | b r l ih =>
    have hs : command W false r = command Z false r := by
      simp only [command,strength,Bool.false_eq_true,if_false,hi,hb]
    rw [path,path,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hs,
      ← map_sub,Causal.apply_norm (command_unitary Z false r),Word.travelA]
    exact ih
  | a r l ih =>
    have hs := kick_diff (P:=P) (h:=h)
      (norm_nonneg (values P h W.A - values P h Z.A))
      (A:=values P h W.A) (B:=values P h Z.A) (fun k => norm_le_pi_norm (values P h W.A - values P h Z.A) k)
      n (r/16) (path Z l x)
    rw [Causal.apply_norm (path_unitary Z l),hx,mul_one,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<16)] at hs
    rw [path,path,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,Word.travelA,
      mul_add,add_comm (price W Z * |r|)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (command W true r (path Z l x)) _).trans
      (add_le_add ?_ (hs.trans_eq ?_))
    · rw [← map_sub,Causal.apply_norm (command_unitary W true r)]
      exact ih
    unfold price
    ring

theorem probability_change (hi : b.index = b'.index) (hb : W.B = Z.B)
    (l v : Word) (α : ℝ) {x : ↥neutral} (hx : ‖x‖ = 1) :
    |ev x (effect W l v α 0) - ev x (effect Z l v α 0)| ≤
      price W Z * (l.travelA + v.travelA) := by
  have hc : ‖port W l v α true x - port Z l v α true x‖ ≤
      (1/2:ℝ) * (price W Z * (l.travelA + v.travelA)) := by
    simp only [port_plus,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply]
    rw [← smul_sub,show path W l x + circle α • path W v x -
      (path Z l x + circle α • path Z v x) =
        (path W l x - path Z l x) + circle α • (path W v x - path Z v x) by
      rw [smul_sub]; abel,norm_smul,norm_div,norm_one,Complex.norm_ofNat,mul_add _ l.travelA]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_add_le _ _).trans (add_le_add (path_change hi hb l hx) ?_)
    rw [norm_smul,circle_norm,one_mul]
    exact path_change hi hb v hx
  rw [born,born,show ((0:Fin 2) == 0) = true from rfl,sq_sub_sq,abs_mul,mul_comm,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hc)
    (show ‖port W l v α true x‖ + ‖port Z l v α true x‖ ≤ 2 by
      linarith only [port_norm W l v α true x,port_norm Z l v α true x,hx])
    (by positivity) ((norm_nonneg _).trans hc)).trans_eq ?_
  ring

#print axioms path_change
#print axioms probability_change

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
