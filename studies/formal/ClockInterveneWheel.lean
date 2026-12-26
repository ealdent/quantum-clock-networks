import Formal.ClockInterveneLadder

/-! A pair at fixed total energy. The two subsystems have opposite spectra and each marginal is stationary. A phase on the first prepares a Fourier basis vector inside the joint energy sector. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Ladder
open scoped Classical
variable {k m : ℕ}
abbrev Port (k : ℕ) := Duo (Fin k)

def vector (i : Fin k) (x : Port k) := χ i x.1 * wavePair x
def projector (i : Fin k) := outer (vector i)
def level (t : ℝ) (a : Fin k) := 4*a.val/((k:ℝ)*t)
def combined (k : ℕ) (t : ℝ) := sumLaw (level (k := k) t) (fun x : Fin k => -level t x)

theorem block {r : Table (Port k)} (h : ∀ i j, r i j ≠ 0 → i.1 = i.2 ∧ j.1 = j.2)
    (t : ℝ) : Invariant (combined k t) r := by
  intro x y z
  by_contra f
  obtain ⟨e,q⟩ := h x y f
  simp [combined,sumLaw,e,q] at z

theorem total_fixed (k : ℕ) (t : ℝ) :
    Invariant (combined k t) (outer (wavePair (I := Fin k))) := by
  apply block
  intro x y e
  constructor
  · by_contra z
    simp [outer,wavePair,z] at e
  by_contra z
  simp [outer,wavePair,z] at e

theorem project_fixed (i : Fin k) (t : ℝ) :
    Invariant (combined k t) (projector i) := by
  apply block
  intro x y e
  constructor
  · by_contra z
    simp [projector,vector,outer,wavePair,z] at e
  by_contra z
  simp [projector,vector,outer,wavePair,z] at e

variable [NeZero k]
def residue (k : ℕ) [NeZero k] (q : Question m) : Fin k :=
  ⟨q.1.val % k,Nat.mod_lt _ (NeZero.pos _)⟩

theorem rotation {t : ℝ} (a : t ≠ 0) (q : Question m) (z : Fin k) :
    Pulse.wave (phase (level t) (fun _ => 0) t q z) = χ (residue k q) z := by
  have b : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [χ,residue,reduce,powers,mode]
  congr 1
  simp only [phase,level,Nat.cast_mul,mul_zero,add_zero]
  field_simp

theorem placed {t : ℝ} (a : t ≠ 0) (q : Question m) :
    expose (level t) (fun _ => 0) t (outer wavePair) q = projector (residue k q) := by
  funext x y
  simp only [expose,Pulse.operate,Pulse.kick,Function.comp_apply,rotation a,
    projector,vector,outer,map_mul]
  ring

theorem dot (i j : Fin k) :
    ∑ x : Port k, vector i x * conj (vector j x) = diagOne i j := by
  have b : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Fintype.sum_prod_type]
  calc
    _ = (k:ℂ)⁻¹ * ∑ a : Fin k, χ i a * conj (χ j a) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · simp only [vector,wavePair,if_true,map_mul]
        rw [mul_mul_mul_comm,norm_amp,Fintype.card_fin,mul_comm]
      · intro u _ h
        simp [vector,wavePair,Ne.symm h]
      simp
    _ = _ := by rw [orthogonality,← mul_assoc,inv_mul_cancel₀ b,one_mul]

theorem projector_state (i : Fin k) : State (projector i) :=
  outer_state _ ((dot i i).trans (by simp [diagOne]))

theorem read (i j : Fin k) : weight (projector i) (projector j) = diagOne i j := by
  calc
    _ = (∑ x : Port k, vector i x * conj (vector j x)) *
        (∑ y : Port k, vector j y * conj (vector i y)) := by
      simp only [weight,projector,outer,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [dot,dot]
      by_cases e : i = j <;> simp [diagOne,e,Ne.symm]
end Ladder
end Decision

end ClockNetwork.Intervene.Visibility
