import TorusCanonicalWordBox
/-! # Operator norm continuity of number-compressed fields on compact coefficient boxes -/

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


open Fock.Bounded (B B_apply B_norm project)
open ADM.Slice.WaveSharp.Particles (term term_sum)

def boxField (n : ℕ) (z : Box m) : Device := B n (array z) (box_sum z) (box_zero z)

theorem field_of_array {z : Box m} {q : Source} (hz : array z = q.array) (n : ℕ) :
    boxField n z = q.field n := by
  unfold boxField Source.field
  congr

private theorem difference (x y : Box m) (k : Fock.Mode) :
    ‖array x k - array y k‖^2 ≤ (2*(m:ℝ))^2 * decay k ^ 2 := by
  rw [← mul_pow,mul_assoc,two_mul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (box_bound x k) (box_bound y k))) _

theorem box_delta (x y : Box m) :
    Summable (fun k => ‖array x k - array y k‖^2) :=
  (decay_square.mul_left ((2*(m:ℝ))^2)).of_nonneg_of_le (fun _ => sq_nonneg _) (difference x y)

private theorem at_core (x y : Box m) (v : Fock.Core) :
    Fock.radiation (fun k => array x k - array y k) (box_delta x y)
      (by intro i; simp only [box_zero,sub_zero]) v =
    Fock.radiation (array x) (box_sum x) (box_zero x) v -
      Fock.radiation (array y) (box_sum y) (box_zero y) v := by
  apply Fock.embed.injective
  apply Fock.incl.injective
  rw [map_sub,map_sub]
  change (∑' k, term (Fock.reindex (fun j => array x j - array y j)) k (Fock.vector v)) =
    (∑' k, term (Fock.reindex (array x)) k (Fock.vector v)) -
    (∑' k, term (Fock.reindex (array y)) k (Fock.vector v))
  rw [← (term_sum (Fock.reindex_sum (box_sum x)) (Fock.vector v)).tsum_sub
    (term_sum (Fock.reindex_sum (box_sum y)) (Fock.vector v))]
  refine tsum_congr fun k => ?_
  simp only [term,Fock.reindex,sub_smul,map_sub]
  abel

theorem field_distance (n : ℕ) (x y : Box m) :
    ‖boxField n x - boxField n y‖ ≤
      Real.sqrt ((∑' k, ‖array x k - array y k‖^2) * (4*(n:ℝ)+2)) := by
  refine le_trans (le_of_eq (congrArg norm ?_))
    (B_norm n (box_delta x y) (by intro i; simp only [box_zero,sub_zero]))
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.sub_apply,boxField,boxField,B_apply,B_apply,B_apply,at_core,
    map_sub,map_sub,map_sub]

theorem field_continuous (n m : ℕ) : Continuous (fun z : Box m => boxField n z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs : Continuous (fun y : Box m => ∑' k, ‖array y k - array x k‖^2) := by
    refine continuous_tsum (f:=fun k y => ‖array y k - array x k‖^2) (fun k => ?_)
      (decay_square.mul_left ((2*(m:ℝ))^2)) (fun k y => ?_)
    · exact ((((continuous_apply k).subtype_val).sub continuous_const).norm.pow 2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact difference y x k
  refine (tendsto_iff_norm_sub_tendsto_zero (f:=fun z : Box m => boxField n z) (a:=𝓝 x) (b:=boxField n x)).mpr ?_
  refine squeeze_zero (fun y => norm_nonneg _) (fun y => field_distance n y x) ?_
  simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),tsum_zero,zero_mul,Real.sqrt_zero]
    using (hs.mul (continuous_const (y:=4*(n:ℝ)+2)) |>.sqrt).tendsto x

#print axioms field_of_array
#print axioms box_delta
#print axioms field_distance
#print axioms field_continuous

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
