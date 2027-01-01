import TorusQuadraticSplitBase
import TorusQuadraticSplitAlgebra
/-! Exact commutation at arbitrary pairs of query times before and after
restriction to the translation-neutral sector. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Real (exp)
open LatticeCharge (Site idx)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff keep keep_apply)
open TorusAtlas.Clip (Window domain data rawQ rawP sqLength)
open AntiWick.Infinite.Packet (Labels)
open Noise (phasePoint)
variable {a s c : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) {A S : Finset Site}

private theorem pairScore_congr (l t : ℝ) (i : Site) {y z : Labels}
    (h : ∀ b : Bool, y (.inr (i,b)) = z (.inr (i,b))) :
    pairScore l (phasePoint β ρ w t y) i = pairScore l (phasePoint β ρ w t z) i := by
  have hi (k : Fin 2) : site (idx i k) = i := rfl
  simp only [pairScore,bandSquare,bandRead,coefficient,phasePoint,data,
    TorusAtlas.Clip.bound_wave,hi,rawQ,rawP,TorusAtlas.Clip.sumLabel,TorusAtlas.Clip.diffLabel,h]

theorem active_congr (l t : ℝ) {y z : Labels}
    (h : ∀ i ∈ A, ∀ b : Bool, y (.inr (i,b)) = z (.inr (i,b))) :
    (active β ρ w A l t).value y = (active β ρ w A l t).value z := by
  rw [active_value,active_value]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i hi => pairScore_congr β ρ w l t i (h i hi))

theorem driver_congr (l t : ℝ) {y z : Labels}
    (hs : ∀ g : Fin 5, y (.inl g) = z (.inl g))
    (h : ∀ i ∈ S, ∀ b : Bool, y (.inr (i,b)) = z (.inr (i,b))) :
    (driver β ρ w S l t).value y = (driver β ρ w S l t).value z := by
  rw [driver_value,driver_value,quad_truncated,quad_truncated]
  refine congrArg (_ * ·) (congrArg₂ (· + ·) ?_
    (Finset.sum_congr rfl fun i hi => pairScore_congr β ρ w l t i (h i hi)))
  simp only [shearScore,phasePoint,data,TorusAtlas.Clip.bound_hom,rawQ,rawP,hs]

variable {i : Site}

theorem driver_E (l t : ℝ) (hi : i ∉ S) (b : Bool) (n m : ℕ) :
    Commute (driver β ρ w S l t).op (Fluct.E (.inr (i,b)) n m) := by
  refine Fluct.E_commutes (C:=(driver β ρ w S l t).toProbe) ?_ _ _
  intro z y
  apply driver_congr
  · exact fun _ => Function.update_of_ne (by simp) _ _
  intro j hj r
  have h : j ≠ i := fun he => hi (he ▸ hj)
  exact Function.update_of_ne (by simp [h]) _ _

theorem active_E (l t : ℝ) (hi : i ∉ A) (b : Bool) (n m : ℕ) :
    Commute (active β ρ w A l t).op (Fluct.E (.inr (i,b)) n m) := by
  rw [active_op]
  exact (driver_E β ρ w l t hi b n m).sub_left
    (driver_E β ρ w l t (Finset.notMem_empty i) b n m)

theorem active_shear_E (A : Finset Site) (l t : ℝ) (g : Fin 5) (n m : ℕ) :
    Commute (active β ρ w A l t).op (Fluct.E (.inl g) n m) := by
  refine Fluct.E_commutes (C:=(active β ρ w A l t).toProbe) ?_ _ _
  intro z y
  exact active_congr β ρ w l t fun _ _ _ => Function.update_of_ne (by simp) _ _

/-- Commuting families for arbitrary times and independent mass parameters. -/
theorem driver_active_mixed (l l' t t' : ℝ) (h : Disjoint S A) :
    Commute (driver β ρ w S l t).op (active β ρ w A l' t').op := by
  let p : AllMode → Prop := Sum.elim (fun _ => False) (fun i => i.1 ∈ A)
  apply SlotAlgebra.commute p
  · rintro (g|⟨i,b⟩) hi
    · exact False.elim hi
    · exact driver_E β ρ w l t (fun hi' => Finset.disjoint_left.mp h hi' hi) b
  · rintro (g|⟨i,b⟩) hi
    · exact active_shear_E β ρ w A l' t' g
    · exact active_E β ρ w l' t' hi b

theorem driver_active_commute (l t t' : ℝ) (h : Disjoint S A) :
    Commute (driver β ρ w S l t).op (active β ρ w A l t').op :=
  driver_active_mixed β ρ w l l t t' h

theorem driver_active_commute_act (l t t' : ℝ) (h : Disjoint S A) :
    Commute (driver β ρ w S l t).act (active β ρ w A l t').act := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun U : Space →L[ℂ] Space => U x.val)
    (driver_active_commute β ρ w l t t' h).eq

theorem active_commute (l t t' : ℝ) (h : Disjoint S A) :
    Commute (active β ρ w S l t).op (active β ρ w A l t').op := by
  rw [active_op]
  exact (driver_active_commute β ρ w l t t' h).sub_left
    (driver_active_commute β ρ w l t t' (by simp))

theorem active_commute_act (l t t' : ℝ) (h : Disjoint S A) :
    Commute (active β ρ w S l t).act (active β ρ w A l t').act := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun U : Space →L[ℂ] Space => U x.val)
    (active_commute β ρ w l t t' h).eq

#print axioms driver_E
#print axioms active_E
#print axioms active_shear_E
#print axioms driver_active_commute
#print axioms driver_active_commute_act
#print axioms active_commute_act

end ADM.Quantum.Osgood.Quadratic
