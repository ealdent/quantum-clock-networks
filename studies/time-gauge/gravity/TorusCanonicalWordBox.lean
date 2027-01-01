import TorusCanonicalWordBase
import SliceFluxActionBound
/-! # Compact coefficient boxes exhausting all graph sources -/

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


open ADM.Slice.GraphFlux (Label creator_val phasor amplitude_bound weighted_mode ν fourth)
open LatticeTT (freq)

/-- Zero at the excluded mode. The nonzero envelope is summable in 3D. -/
def decay (k : Fock.Mode) := if k.1 = 0 then (0:ℝ) else 1 / freq k.1 ^ 4

theorem decay_nonneg (k : Fock.Mode) : 0 ≤ decay k := by
  unfold decay
  split <;> positivity

theorem decay_sum : Summable decay := by
  have hi : Function.Injective (fun m : Label => (m,false)) := fun _ _ e => congrArg Prod.fst e
  have hs : Summable (fun m : Label => decay m.val) := by
    apply (fourth.comp_injective hi).congr
    intro m
    simp only [Function.comp_def,ν,decay,if_neg m.property]
  refine (Subtype.val_injective (p:=fun k : Fock.Mode => k.1 ≠ 0) |>.summable_iff
    (f:=decay) (fun k hk => ?_)).mp hs
  have hz : k.1 = 0 := Classical.byContradiction fun hn => hk ⟨⟨k,hn⟩,rfl⟩
  simp [decay,hz]

theorem majorize (q : Source) : ∃ B : ℝ, ∀ k, ‖q.array k‖ ≤ B * decay k := by
  refine ⟨4 * ADM.Slice.GraphFlux.energyRoot q.T
    ((ADM.Slice.GraphFlux.twiceAdvance q.T)^[3] q.F),?_⟩
  rintro ⟨k,i⟩
  by_cases hk : k = 0
  · subst k; rw [q.zero]; simp [decay]
  let m : Label := ⟨(k,i),hk⟩
  change ‖ADM.Slice.GraphFlux.creator q.T q.F m.val‖ ≤ _ * decay (k,i)
  rw [creator_val,decay,if_neg hk]
  exact amplitude_bound (a:=fun j => ADM.Slice.GraphFlux.coefficient q.T j q.F)
    (weighted_mode q.space 3 q.F) m

/-- Countably many compact sets of complex mode arrays. -/
abbrev Box (m : ℕ) := ∀ k : Fock.Mode, ↥(_root_.Metric.closedBall (0:ℂ) ((m:ℝ)*decay k))

def array (z : Box m) (k : Fock.Mode) := (z k).val

theorem box_bound (z : Box m) (k : Fock.Mode) : ‖array z k‖ ≤ m * decay k := by
  simpa only [array,_root_.Metric.mem_closedBall,dist_zero_right] using (z k).property

theorem box_zero (z : Box m) (i : Fin 2) : array z (0,i) = 0 := by
  apply norm_le_zero_iff.mp
  simpa [decay] using box_bound z (0,i)

theorem exhausted (q : Source) :
    ∀ᶠ m : ℕ in atTop, ∃ z : Box m, array z = q.array := by
  obtain ⟨B,hB⟩ := majorize q
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with m hm
  refine ⟨fun k => ⟨q.array k,?_⟩,rfl⟩
  rw [_root_.Metric.mem_closedBall,dist_zero_right]
  exact (hB k).trans (mul_le_mul_of_nonneg_right hm (decay_nonneg _))

theorem decay_square : Summable (fun k => decay k ^ 2) := by
  refine (decay_sum.mul_left (∑' k, decay k)).of_nonneg_of_le (fun k => sq_nonneg _) ?_
  intro k
  rw [sq]
  exact mul_le_mul_of_nonneg_right (decay_sum.le_tsum k (fun j _ => decay_nonneg j))
    (decay_nonneg _)

theorem box_sum (z : Box m) : Summable (fun k => ‖array z k‖^2) := by
  refine (decay_square.mul_left ((m:ℝ)^2)).of_nonneg_of_le (fun k => sq_nonneg _) ?_
  intro k
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (box_bound z k) _

#print axioms decay_nonneg
#print axioms decay_sum
#print axioms majorize
#print axioms box_bound
#print axioms box_zero
#print axioms exhausted
#print axioms decay_square
#print axioms box_sum

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
