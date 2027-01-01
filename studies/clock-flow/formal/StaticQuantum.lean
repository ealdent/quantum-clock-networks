import ClockFlow.StaticRecover

/-! Every conflict with one fixed stationary state model has a certificate involving at most the square of the system dimension. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module Matrix Conserving
open GroundRelation (density)
open Tag (weight)
open Answer (dot)
open scoped ComplexOrder MatrixOrder
variable {T I G : Type*} [Fintype I] [DecidableEq I] {X Y R U A B : Operator I}
  {H : G → Operator I} {W : Set (Operator I)} {F : T → Operator I} {p δ : T → ℝ}
variable {P : G → Operator I}
open scoped Matrix.Norms.L2Operator

def probability (F : T → Operator I) : T → Operator I →L[ℝ] ℝ := fun t => test (F t)

def record (W : Set (Operator I)) (F : T → Operator I) (p δ : T → ℝ) :=
  ∃ X ∈ W, ∀ t, |p t-(trace (X*F t)).re|≤δ t

theorem whole : record W F p δ ↔ fits W (probability F) p δ Set.univ := by
  simp only [record,fits,Set.mem_univ,forall_const,probability,test_eq]

theorem small [Nonempty I] (m : Model W) (q : ∀ X ∈ W, density X) :
    record W F p δ ↔ ∀ s : Finset T, s.card≤Fintype.card I^2 →
      ∃ X ∈ W, ∀ t ∈ s, |p t-(trace (X*F t)).re|≤δ t := by
  obtain ⟨o⟩ := ‹Nonempty I›
  have e : Set.InjOn (encode o) W := fun _ i _ j => recover o (q _ i) (q _ j)
  rw [whole,global m _ e,count]
  rfl

theorem limit [Nonempty I] (m : Model W) (q : ∀ X ∈ W, density X) (d : ∀ t, 0≤δ t) :
    ¬record W F p δ ↔ ∃ s : Finset T, s.card≤Fintype.card I^2 ∧
      evidence W (probability F) p δ s := by
  obtain ⟨o⟩ := ‹Nonempty I›
  have e : Set.InjOn (encode o) W := fun _ i _ j => recover o (q _ i) (q _ j)
  rw [whole,alternative m d _ e,count]

theorem constrained [Nonempty I] (h : (states H P).Nonempty) (d : ∀ t, 0≤δ t) :
    ¬record (states H P) F p δ ↔ ∃ s : Finset T, s.card≤Fintype.card I^2 ∧
      evidence (states H P) (probability F) p δ s :=
  limit (model h) (fun _ a => a.1) d

theorem timeless [Nonempty I] (h : (stationary H).Nonempty) (d : ∀ t, 0≤δ t) :
    ¬record (stationary H) F p δ ↔ ∃ s : Finset T, s.card≤Fintype.card I^2 ∧
      ∃ c : s → ℝ, ∑ t, |c t|=1 ∧ ∀ X ∈ stationary H,
        score c (fun t => (trace (X*F t)).re) + radius c (fun t => δ t) <
        score c (fun t => p t) := by
  unfold stationary at *
  rw [constrained h d]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [evidence,← separate (model h) (fun t : s => d t),operational (model h) (fun t : s => d t)]
  rfl

end ClockFlow.StaticTest
