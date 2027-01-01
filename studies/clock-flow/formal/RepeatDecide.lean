import ClockFlow.RepeatWitness
import ClockFlow.RepeatWhole

/-! One occurrence and a binary projective comparison detect every
difference detectable with any fixed number of occurrences. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def repeats (H : D → Operator I) (R U V : Operator I) :=
  ∀ P ∈ symmetries H, IsStarProjection P → disagree P (Vᴴ*U) R=disagree P (Vᴴ*V) R

theorem identical.one (h : identical H R U V) (v : allowed H V)
    (p : P ∈ symmetries H) :
    channel (Vᴴ*U) (channel P R)=channel (Vᴴ*V) (channel P R) := by
  rw [← compose,← compose]
  let F : Expression I := fun X => Vᴴ*X*P
  have k : uses H 1 F := ((uses.box (H:=H)).product (allowed_iff.mp v.adj).2).together
    (uses.part p)
  exact h 1 F F k k

theorem identical.twice (h : identical H R U V) (v : allowed H V) : repeats H R U V := by
  intro P p _
  unfold disagree
  rw [h.one v p,h.one v ((symmetries H).sub_mem (here_one H) p)]

theorem repeats.linear (m : repeats H R U V) (r : 0 ≤ R) (v : allowed H V) :
    hidden H R (Vᴴ*U) := by
  refine hidden_iff.mpr fun P a p => (no_mismatch p r).mp ?_
  rw [m P a p,before v.1,no_mismatch p r,Matrix.one_mul,Matrix.mul_one]

theorem linear_criterion (u : allowed H U) (v : allowed H V) (r : 0 ≤ R)
    (w : R ∈ symmetries H) : identical H R U V ↔ hidden H R (Vᴴ*U) :=
  ⟨fun h => (h.twice v).linear r v,fun h =>
    h.every_protocol u v (nonneg_iff_posSemidef.mp r).isHermitian w⟩

theorem binary_criterion (u : allowed H U) (v : allowed H V) (r : 0 ≤ R)
    (w : R ∈ symmetries H) : ¬identical H R U V ↔ possibleSignal H R U V := by
  rw [linear_criterion u v r w,special_test v r]

theorem faithful_criterion (u : allowed H U) (v : allowed H V) (r : 0 ≤ R)
    (w : R ∈ symmetries H) (k : IsUnit R) :
    identical H R U V ↔ ∀ B ∈ symmetries H, Commute (Vᴴ*U) B := by
  rw [linear_criterion u v r w,whole k]

end ClockFlow.Repeat
