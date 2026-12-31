import TorusCanonicalAutonomousPhysical
import TorusCanonicalAutonomousReverse
import TorusCanonicalAutonomousOutput
/-! # Exact idle-register cost and reversible consistency -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

theorem fixed_links [Fintype κ] (m : Program A κ) (z : Book A) :
    constraint m z = 0 ↔ ∀ e, let l := m.link e
      turn l.gate (both (z l.src) (z l.dst)) = both (z l.src) (z l.dst) := by
  rw [constraint_zero]
  exact forall_congr' fun e => (turn_fixed (m.link e).gate _ _).symm

theorem busy_nonneg (ι : Type) [Fintype ι] (N : ℕ) : 0 ≤ busy ι N := by
  unfold busy
  positivity

theorem success_mem (ι : Type) [Fintype ι] (N : ℕ) : success ι N ∈ Set.Icc 0 1 :=
  ⟨by unfold success; positivity, by linarith [weights ι N,busy_nonneg ι N]⟩

/-- Sharp cost for an equally weighted history with a flag only on
finished, idle slots. No limit or precision assumption on the gates. -/
theorem idle_cost (ι : Type) [Fintype ι] (N : ℕ) (e : ℝ) :
    busy ι N ≤ e ↔ (1-e) * Fintype.card ι ≤ e * (N+1) := by
  have hf : 0 < ‖factor (ι ⊕ Fin (N+1))‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr (factor_ne (Sum.inr (0 : Fin (N+1))))) 2
  conv_rhs => rw [← mul_le_mul_iff_left₀ hf,mul_assoc,mul_assoc]
  change busy ι N ≤ e ↔ (1-e) * busy ι N ≤ e * success ι N
  have hw := congrArg (fun r : ℝ => e*r) (weights ι N)
  dsimp only at hw
  constructor <;> intro h <;> linarith

def extra (k : ℕ) : ℕ := k * (2*k+3)

theorem busy_bound (k : ℕ) : busy (Step k) (extra k) ≤ 1 / ((k:ℝ) + 1) := by
  rw [idle_cost,slots,extra]
  push_cast
  field_simp
  linarith

#print axioms fixed_links
#print axioms busy_nonneg
#print axioms success_mem
#print axioms idle_cost
#print axioms busy_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
