import BargmannHistory

/-! # A neutral vacuum transition as a calibrated local clock -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open ScaleQuantum
namespace Model

variable (A : Model ι) {n : ℕ} {r : ℝ}

def Reads (r : ℝ) (p : A.Basis n) : Prop :=
  ∃ ψ : A.Physical n, ‖ψ‖ = 1 ∧ probability p (ψ r) = 1/2 ∧
    deriv (fun t => probability p (ψ t)) r ≠ 0 ∧
    ∃ δ > 0, InjOn (fun t => probability p (ψ t)) (Ioo (r-δ) (r+δ))

def response (r : ℝ) (p : A.Basis n) : ℝ :=
  A.rate^2 * ‖A.block n r p (A.vacuum n)‖^2

theorem probability_limit (r : ℝ) (p : A.Basis n) (hp : p ≠ A.vacuum n) :
    Tendsto (fun t => probability p (A.U n t r (ket (A.vacuum n))) / (t-r)^2)
      (𝓝[≠] r) (𝓝 (A.response r p)) :=
  (A.window n).quadratic_transition A.rate (mem_univ r) hp

theorem detects {μ : Multiset ι} (hle : μ.card ≤ n) (hμ : μ ≠ 0)
    (h : A.H r μ 0 ≠ 0) :
    ∃ p : A.Basis n, p.val = μ ∧ p ≠ A.vacuum n ∧ A.Reads r p ∧
      A.response r p = A.rate^2 * ‖A.H r μ 0‖^2 ∧ 0 < A.response r p := by
  have he : μ ∈ A.support n := (A.mem_support n μ).mpr
    ⟨hle,(A.sector r _ _ h).trans A.empty⟩
  let p : A.Basis n := ⟨μ,he⟩
  have hn : p ≠ A.vacuum n := fun e => hμ (congrArg Subtype.val e)
  exact ⟨p,rfl,hn,A.has_clock p _ hn h,rfl,mul_pos (sq_pos_of_ne_zero A.moving)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))⟩

#print axioms detects
#print axioms probability_limit

end Model

end ADM.Quantum.Bargmann
