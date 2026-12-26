import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Group
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Basic

/- The dial readings form a finite group G, for example the hours of a
   cyclic clock face. The system is a vector space V on which G acts by ρ.
   A kinematical vector assigns a system vector to each reading. The
   physical vectors are the ones fixed by turning the dial and acting on
   the system together. The group need not be commutative, and its
   multiplication is not an order. -/
namespace GroupDial
variable {G 𝕜 V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable (ρ : G →* (V →ₗ[𝕜] V))

/-- Fixed by the joint action of the dial and the system. -/
def physical (f : G → V) : Prop := ∀ h g, f (h * g) = ρ h (f g)

/-- Average over the joint action. -/
def average (f : G → V) : G → V :=
  fun g => (Fintype.card G : 𝕜)⁻¹ • ∑ h, ρ h (f (h⁻¹ * g))

omit [DecidableEq G] in
theorem average_physical (f : G → V) : physical ρ (average ρ f) := by
  intro h g
  simp only [average, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_assoc]

omit [DecidableEq G] in
theorem average_fixed (card : (Fintype.card G : 𝕜) ≠ 0) (f : G → V) (hf : physical ρ f) :
    average ρ f = f := by
  funext g
  have e : ∀ h : G, ρ h (f (h⁻¹ * g)) = f g := by
    intro h
    rw [← hf h (h⁻¹ * g), mul_inv_cancel_left]
  simp only [average, e, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜,
    smul_smul, inv_mul_cancel₀ card, one_smul]

/-- **Propagator.** The average of a vector placed at reading k, looked
    at on reading l, is the system action of the group element that turns
    k into l, divided by the number of readings. -/
theorem propagator (k l : G) (v : V) :
    average ρ (Pi.single k v) l = (Fintype.card G : 𝕜)⁻¹ • ρ (l * k⁻¹) v := by
  simp only [average]
  congr 1
  rw [Finset.sum_eq_single (l * k⁻¹)]
  · have e : (l * k⁻¹)⁻¹ * l = k := by group
    rw [e, Pi.single_eq_same]
  · intro h _ hne
    have : h⁻¹ * l ≠ k := by
      intro e
      apply hne
      rw [← e]; group
    rw [Pi.single_eq_of_ne this, map_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **Neutral dial.** Keeping one reading of a physical vector and
    averaging returns the same vector divided by the number of readings. -/
theorem code (f : G → V) (hf : physical ρ f) (k : G) :
    average ρ (Pi.single k (f k)) = (Fintype.card G : 𝕜)⁻¹ • f := by
  funext l
  rw [propagator, Pi.smul_apply, ← hf, inv_mul_cancel_right]

omit [Fintype G] [DecidableEq G] in
/-- **Frozen frame.** Undoing the system action reading by reading turns
    the physical vectors into exactly the constant ones. -/
theorem frozen (f : G → V) : physical ρ f ↔ ∀ g, ρ g⁻¹ (f g) = f 1 := by
  constructor
  · intro hf g
    rw [← hf g⁻¹ g, inv_mul_cancel]
  · intro c h g
    have back (a : G) (v : V) : ρ a (ρ a⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have e1 : f (h * g) = ρ (h * g) (f 1) := by
      rw [← c (h * g), back]
    have e2 : f g = ρ g (f 1) := by
      rw [← c g, back]
    rw [e1, e2, map_mul, Module.End.mul_apply]

#print axioms average_physical
#print axioms average_fixed
#print axioms propagator
#print axioms code
#print axioms frozen
end GroupDial
