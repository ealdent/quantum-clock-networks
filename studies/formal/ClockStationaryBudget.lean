import Formal.ClockStationaryFaithful

/-!
A faithful marker keeps the first two moments of the original system
Hamiltonian for every state. The joint energy on its code must act as
the free law. No marker spectrum is assumed in advance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness
variable {F K : Operator X} {a : ℝ} {R : Operator Y}
def faithful (F K : Operator X) (a : ℝ) (R : Operator Y) (V : Offset.Map X (X × Y)) :=
    SymmetricOp R ∧ (∀ u, weight (V u) = weight u) ∧
    (∀ u, V (F u) = joined (F+(a:ℂ) • K) R (V u)) ∧
    moments V (F+(a:ℂ) • K) (joined (F+(a:ℂ) • K) 0)

def sizes (F K : Operator X) (a : ℝ) : Set ℕ :=
  {d | ∃ (Y : Type) (_ : Fintype Y) (R : Operator Y) (V : Offset.Map X (X × Y)),
    Fintype.card Y = d ∧ faithful F K a R V}

theorem combined (f : SymmetricOp F) (s : SymmetricOp K) (a : ℝ) :
    SymmetricOp (F+(a:ℂ) • K) := by
  intro u v
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Selection.dot_add_r,
    Universal.dot_plus,Selection.dot_scale_r,Selection.dot_scale_l,Complex.conj_ofReal,f u v,s u v]

theorem zero_herm (Y : Type) [Fintype Y] : SymmetricOp (0:Operator Y) :=
  fun u v => by simp [dot]

theorem admissible {E : I → ℝ} (B : Bands K E) (a : ℝ)
    (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) :
    faithful F K a (counter E a) (mark B) := by
  refine ⟨Monitor.paint_sym _,isometry B,intertwine B a f c,?_⟩
  have t := combined f s a
  apply (preserve _ (isometry B) t (joined_sym _ _ t (zero_herm I))).mpr
  intro u
  funext ⟨x,i⟩
  change B.part i ((F+(a:ℂ) • K) u) x =
    (F+(a:ℂ) • K) (B.part i u) x + (0:I → ℂ) i
  rw [Pi.zero_apply,add_zero,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    commute_apply _ _ (B.commute F f c i),commute_apply _ _ (B.commute K s (Commute.refl _) i),
    LinearMap.add_apply,LinearMap.smul_apply]

end ClockNetwork.Stationary
