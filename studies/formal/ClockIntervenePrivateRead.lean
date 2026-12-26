import Formal.ClockIntervenePrivateGate

/-! The detector supplies its answer without access to the choice registers. Its product with a final label readout is one normalized joint measurement. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
variable [Fintype O] (T : Detector A O)

def effect (v : Question m × O) (x y : Question m × A) :=
  if x.1 = v.1 ∧ y.1 = v.1 then T.E v.2 x.2 y.2 else 0

theorem positive (v : Question m × O) : Positive (effect T v) := by
  obtain ⟨I,b,f,h⟩ := T.pos v.2
  refine ⟨I,b,fun x i => if x.1 = v.1 then f x.2 i else 0,?_⟩
  intro x y
  by_cases a : x.1 = v.1 <;> by_cases c : y.1 = v.1 <;>
    simp [effect,a,c,h]

theorem complete (m : ℕ) : ∑ v : Question m × O, effect T v = diagOne := by
  funext x y
  have u := congrFun (congrFun T.full x.2) y.2
  simp only [sum_apply] at u
  rw [Fintype.sum_prod_type,sum_apply,sum_eq_single x.1]
  · rw [sum_apply]
    by_cases e : x.1 = y.1
    · simp [effect,e,u,diagOne,Prod.ext_iff]
    have n : x ≠ y := fun h => e (congrArg Prod.fst h)
    simp [effect,Ne.symm e,n,diagOne]
  · intro q _ k
    rw [sum_apply]
    funext z
    simp [sum_apply,effect,Ne.symm k]
  · simp

def report (m : ℕ) : Detector (Question m × A) (Question m × O) :=
  ⟨effect T,positive T,complete T m⟩

/-- With zero control energy, this measurement conserves energy
whenever the chosen fixed detector does. -/
theorem commutes {L : A → ℝ} (s : ∀ o, Invariant L (T.E o)) (v : Question m × O) :
    Invariant (ignoreLabel L) ((report T m).E v) := by
  intro x y h
  simp only [report,effect,s v.2 x.2 y.2 h,ite_self]

variable [Fintype A]

theorem reads (R : Table (Question m × A)) (q : Question m) (o : O) :
    (report T m).output R (q,o) = T.output (block R q) o := by
  unfold Detector.output weight
  congr 1
  rw [Fintype.sum_prod_type,sum_eq_single q]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type,sum_eq_single q]
    · simp only [report,effect,and_self,if_true,block]
    · intro w _ e
      simp [report,effect,e]
    · simp
  · intro w _ e
    simp [report,effect,e]
  · simp

def trial (H K : A → ℝ) (t : ℝ) (R : Table (Question m × A)) :=
  (report T m).output (applyGate H K t R)

/-- Full unconditional answer law, including the two private labels. -/
theorem law (H K : A → ℝ) (t : ℝ) {R : Table (Question m × A)} {ρ : Table A}
    (s : Fresh R ρ) (q : Question m) (o : O) :
    trial T H K t R (q,o) = portion m * T.output (drive H K t q ρ) o := by
  rw [trial,reads]
  unfold Detector.output weight
  simp only [driven_block H K t s,mul_assoc,← mul_sum,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem any_reading (H K : A → ℝ) (t : ℝ) (ρ : Table A) (m : ℕ) (l r a b : Bool) :
    trial T H K t (prepare m l r ρ) = trial T H K t (prepare m a b ρ) := by
  funext ⟨q,o⟩
  rw [law T H K t (fresh _ _ _ _),law T H K t (fresh _ _ _ _)]

theorem uniform (H K : A → ℝ) (t : ℝ) {R : Table (Question m × A)} {ρ : Table A}
    (s : Fresh R ρ) (h : State ρ) (q : Question m) :
    ∑ o, trial T H K t R (q,o) = (m:ℝ)⁻¹ * (m:ℝ)⁻¹ := by
  simp only [law T H K t s,← mul_sum,(T.valid (valid_drive h H K t q)).total,mul_one,portion_eq]

end Internal
end Decision

end ClockNetwork.Intervene.Visibility
