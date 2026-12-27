import ClockFlow.PairedSelector

/-! The exchange is compatible with charges insensitive to the
exchange and block diagonal across the selected and unselected sectors. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

variable {f : I → I} {d : I → Prop} [DecidablePred d]

theorem gate_commutes (h : Function.Involutive f) (b : ∀ i, d (f i) ↔ d i)
    (u : ∀ i j, A (f i) (f j)=A i j)
    (z : ∀ i j, A i j≠0 → (d i ↔ d j)) : Commute A (gate f d) := by
  ext i j : 1
  rw [right h b,left,← u i (f j),h]
  by_cases a : A (f i) j=0
  · simp [a]
  have k := (b i).symm.trans (z _ _ a)
  simp only [k]

theorem both (a : Commute A B) (c : Commute A P) :
    Commute A ((1/2:ℝ) • (B+P)) := (a.add_right c).smul_right _

theorem half_sum (b : effect B) (p : effect P) :
    effect ((1/2:ℝ) • (B+P)) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨smul_nonneg h (add_nonneg b.1 p.1),?_⟩
  apply (smul_le_smul_of_nonneg_left (add_le_add b.2 p.2) h).trans_eq
  module

theorem sign_dot (r : GroundRelation.density R) (A : Operator I) :
    dot R (Coherence.fromSign A)=1/2+dot A R/2 := by
  rw [Coherence.fromSign,scale_score,add_score,dot_max,mass,r.2,Complex.one_re,dot_symm R]
  ring

theorem sign_stays (a : Commute A B) : Commute A (Coherence.fromSign B) :=
  ((Commute.one_right A).add_right a).smul_right _

end ClockFlow.Paired
