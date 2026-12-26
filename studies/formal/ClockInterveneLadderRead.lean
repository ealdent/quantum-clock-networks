import Formal.ClockInterveneWheel

/-! A measurement resolves the Fourier vectors on the matching energy shell and assigns every off-shell input an answer. No outcomes are discarded. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Ladder
open scoped Classical
variable {k m : ℕ}
def elsewhere (k : ℕ) : Table (Port k) := fun x y =>
  if x.1 = x.2 then 0 else diagOne x y

theorem elsewhere_pos (k : ℕ) : Positive (elsewhere k) := by
  refine ⟨Port k,inferInstance,fun x y => if x.1 = x.2 then 0 else diagOne x y,?_⟩
  intro i j
  by_cases a : i = j
  · subst j
    by_cases h : i.1 = i.2 <;> simp [elsewhere,diagOne,h]
  by_cases h : i.1 = i.2 <;> by_cases e : j.1 = j.2 <;>
    simp [elsewhere,diagOne,h,e,a]

theorem elsewhere_fixed (k : ℕ) (t : ℝ) : Invariant (combined k t) (elsewhere k) := by
  intro i j h
  have a : i ≠ j := fun z => h (by rw [z])
  simp [elsewhere,diagOne,a]

variable [NeZero k]
theorem finished :
    ∑ i : Fin k, projector i + elsewhere k = diagOne := by
  funext x y
  simp only [Pi.add_apply,sum_apply]
  by_cases e : x.1 = x.2
  · by_cases g : y.1 = y.2
    · have u : (x.1 = y.1) ↔ x = y := by simp [Prod.ext_iff,e,g]
      have b : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      calc
        _ = (k:ℂ)⁻¹ * ∑ i : Fin k, χ x.1 i * conj (χ y.1 i) := by
          simp only [elsewhere,e,if_true,add_zero,mul_sum]
          refine sum_congr rfl fun i _ => ?_
          simp only [projector,vector,outer,wavePair,map_mul,e,g,if_true]
          rw [mul_mul_mul_comm,norm_amp,Fintype.card_fin,mul_comm,reflect i,reflect i]
        _ = diagOne x y := by
          rw [orthogonality,← mul_assoc,inv_mul_cancel₀ b,one_mul]
          simp [diagOne,u]
    have z : x ≠ y := by rintro rfl; contradiction
    simp [projector,vector,outer,wavePair,e,g,elsewhere,diagOne,z]
  simp [projector,vector,outer,wavePair,e,elsewhere]

abbrev Reply (k m : ℕ) := Fin k ⊕ Fin m

variable [NeZero m]

def effects (k m : ℕ) [NeZero m] : Reply k m → Table (Port k)
  | .inl i => projector i
  | .inr j => if j = 0 then elsewhere k else 0

def probeAll (k m : ℕ) [NeZero k] [NeZero m] : Detector (Port k) (Reply k m) where
  E := effects k m
  pos := by
    rintro (i|j)
    · exact (projector_state i).gram
    dsimp only [effects]
    split
    · exact elsewhere_pos _
    exact null_pos
  full := by
    rw [Fintype.sum_sum_type]
    simp [effects,finished]

theorem conserving (t : ℝ) (y : Reply k m) :
    Invariant (combined k t) ((probeAll k m).E y) := by
  cases y
  · exact project_fixed _ t
  simp only [probeAll,effects]
  split
  · exact elsewhere_fixed _ t
  exact fun _ _ _ => rfl

theorem observed {t : ℝ} (a : t ≠ 0) (q : Question m) :
    (probeAll k m).output (expose (level t) (fun _ => 0) t (outer wavePair) q)
      (.inl (residue k q)) = 1 := by
  rw [placed a]
  simp [Detector.output,probeAll,effects,read,diagOne]
end Ladder
end Decision

end ClockNetwork.Intervene.Visibility
