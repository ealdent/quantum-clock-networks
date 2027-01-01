import TorusQuadraticSplit
import TorusQuadraticBridgeWhole
/-! The full clipped quadratic generator, with the selected pairs removed. -/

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

/-- All five shears and all waves outside A. No frequency cutoff. -/
def bystander (A : Finset Site) (t : ℝ) : Detector where
  toProbe := Noise.minus (oscillator β ρ w t).toProbe (active β ρ w A 0 t).toProbe
  invariant j τ z := congrArg₂ (· - ·)
    ((oscillator β ρ w t).invariant j τ z) ((active β ρ w A 0 t).invariant j τ z)

theorem bystander_op (A : Finset Site) (t : ℝ) :
    (bystander β ρ w A t).op = (oscillator β ρ w t).op - (active β ρ w A 0 t).op :=
  Noise.sub_op (fun _ => rfl)

theorem bystander_regular (A : Finset Site) : TimeContinuous (bystander β ρ w A) := by
  intro t ε hε
  filter_upwards [oscillator_regular β ρ w t _ (half_pos hε),
    active_regular β ρ w A 0 t _ (half_pos hε)] with r hr hs z
  change |((oscillator β ρ w r).value z - (active β ρ w A 0 r).value z) -
    ((oscillator β ρ w t).value z - (active β ρ w A 0 t).value z)| < ε
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add (hr z) (hs z)).trans_eq (add_halves _))

theorem oscillator_split (A : Finset Site) (t : ℝ) :
    (oscillator β ρ w t).op =
      (bystander β ρ w A t).op + (active β ρ w A 0 t).op := by
  rw [bystander_op,sub_add_cancel]

theorem oscillator_split_act (A : Finset Site) (t : ℝ) :
    (oscillator β ρ w t).act =
      (bystander β ρ w A t).act + (active β ρ w A 0 t).act := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun U : Space →L[ℂ] Space => U x.val) (oscillator_split β ρ w A t)

/-- Exhausting the unselected sites while retaining the shear cost. -/
theorem bystander_limit (A : Finset Site) (t : ℝ) (z : Labels) :
    Tendsto (fun S => (driver β ρ w (S \ A) 0 t).value z) atTop
      (𝓝 ((bystander β ρ w A t).value z)) := by
  have hu : Tendsto (fun S => (driver β ρ w S 0 t).value z) atTop
      (𝓝 ((oscillator β ρ w t).value z)) :=
    (pureCost_limit β ρ w t z).const_mul (-exp (s+t)/c)
  refine (hu.sub_const ((active β ρ w A 0 t).value z)).congr' ?_
  filter_upwards [eventually_ge_atTop A] with S hS
  rw [driver_split_value β ρ w 0 t hS,add_sub_cancel_right]

theorem bystander_congr (t : ℝ) {y z : Labels}
    (hs : ∀ g : Fin 5, y (.inl g) = z (.inl g))
    (h : ∀ i ∉ A, ∀ b : Bool, y (.inr (i,b)) = z (.inr (i,b))) :
    (bystander β ρ w A t).value y = (bystander β ρ w A t).value z := by
  refine tendsto_nhds_unique (bystander_limit β ρ w A t y)
    ((bystander_limit β ρ w A t z).congr' ?_)
  exact Eventually.of_forall fun S =>
    (driver_congr β ρ w 0 t hs (fun i hi => h i (Finset.mem_sdiff.mp hi).2)).symm

theorem bystander_E (t : ℝ) {i : Site} (hi : i ∈ A) (b : Bool) (n m : ℕ) :
    Commute (bystander β ρ w A t).op (Fluct.E (.inr (i,b)) n m) := by
  refine Fluct.E_commutes (C:=(bystander β ρ w A t).toProbe) ?_ _ _
  intro z y
  apply bystander_congr
  · exact fun _ => Function.update_of_ne (by simp) _ _
  intro j hj r
  have h : j ≠ i := fun he => hj (he.symm ▸ hi)
  exact Function.update_of_ne (by simp [h]) _ _

/-- Every bounded operation on the selected slots, understood via commutation
with all other matrix units, commutes with the bystander generator. -/
theorem bystander_commute (A : Finset Site) (t : ℝ) {B : Space →L[ℂ] Space}
    (hs : ∀ g : Fin 5, ∀ n m : ℕ, Commute B (Fluct.E (.inl g) n m))
    (hh : ∀ i ∉ A, ∀ b : Bool, ∀ n m : ℕ, Commute B (Fluct.E (.inr (i,b)) n m)) :
    Commute (bystander β ρ w A t).op B := by
  let p : AllMode → Prop := Sum.elim (fun _ => False) (fun i => i.1 ∈ A)
  apply SlotAlgebra.commute p
  · rintro (g|⟨i,b⟩) hi
    · exact False.elim hi
    · exact bystander_E β ρ w t hi b
  · rintro (g|⟨i,b⟩) hi
    · exact hs g
    · exact hh i hi b

theorem bystander_active_commute (A : Finset Site) (t t' : ℝ) :
    Commute (bystander β ρ w A t).op (active β ρ w A 0 t').op :=
  bystander_commute β ρ w A t (active_shear_E β ρ w A 0 t')
    (fun _ hi => active_E β ρ w 0 t' hi)

theorem bystander_active_commute_act (A : Finset Site) (t t' : ℝ) :
    Commute (bystander β ρ w A t).act (active β ρ w A 0 t').act := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun U : Space →L[ℂ] Space => U x.val)
    (bystander_active_commute β ρ w A t t').eq

#print axioms bystander_regular
#print axioms oscillator_split_act
#print axioms bystander_limit
#print axioms bystander_E
#print axioms bystander_commute
#print axioms bystander_active_commute_act

end ADM.Quantum.Osgood.Quadratic
