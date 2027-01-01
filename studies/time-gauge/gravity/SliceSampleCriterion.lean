import SliceBinaryGenWitness

/-! # Exact classification using one constant lapse and three periodic pulses -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Binary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def Passes (D : Direct.Bundle) (P : Bool → Op E) (R : Bool → ℝ) (h : ℝ) : Prop :=
  ∀ i : Fin 3,
    let J := gen D P R h (regular_one site) (regular_zero site)
    let K := gen D P R h (regular_pulse site (i,false)) (regular_zero site)
    J*K - K*J = raised D P R h (regular_one site) (regular_zero site)
      (regular_pulse site (i,false)) (regular_zero site)

/-- An idempotent splits the sampled algebra on the entire patch. -/
theorem orthogonal (Q : Op E) (hq : Q*Q = Q) (i k : Bool) :
    weights Q i * weights Q k = if i = k then weights Q i else 0 := by
  cases i <;> cases k <;> simp [weights,mul_sub,sub_mul,hq]

theorem passes_iff (D : Direct.Bundle) (Q : Op E) (R : Bool → ℝ) {h : ℝ}
    (hh : h ≠ 0) {z : Jet} (hz : z ∈ D.patch.dom)
    (hne : (D.chart (R false)).g z.1 ≠ (D.chart (R true)).g z.1) :
    Passes D (weights Q) R h ↔ Q * Q = Q := by
  constructor
  · intro hp
    by_contra hq
    obtain ⟨i,hi⟩ := metric_failure D Q R hh (sub_ne_zero.mpr (Ne.symm hq)) hz hne
    exact hi (hp i)
  · intro hq i
    exact hypersurface _ _ _ _ _ _ _ _ (orthogonal Q hq)

#print axioms orthogonal
#print axioms passes_iff

end Sample

end ADM.Slice
