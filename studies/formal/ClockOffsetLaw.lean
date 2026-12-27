import Formal.ClockOffsetProduct

/-!
The stationary law is a sum of nonnegative quadratic
penalties. Only the two source terms vary. Its whole
zero set is exactly the ray encoded by the chosen inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (u : Space d X → ℂ)

def cost := ∑ p, ∑ a, weight (residual A B p (row u p) a)
def energy := cost A B u + localCost true (pin φ) u + localCost false (pin ψ) u
def prepare := encode A B (inputs φ ψ)

theorem cost_nn : 0 ≤ cost A B u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nn _

theorem minimum : 0 ≤ energy A B φ ψ u :=
  add_nonneg (add_nonneg (cost_nn ..) (local_nonneg ..)) (local_nonneg ..)

theorem common_iff : cost A B u = 0 ↔ Common A B u := by
  rw [cost,sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => weight_nn _)]
  simp only [Common,Compatible,sum_eq_zero_iff_of_nonneg (fun _ _ => weight_nn _),
    mem_univ,forall_true_left,Selection.weight_zero]

theorem zero_iff : energy A B φ ψ u = 0 ↔ Common A B u ∧
    localCost true (pin φ) u = 0 ∧ localCost false (pin ψ) u = 0 := by
  rw [energy,add_eq_zero_iff_of_nonneg (add_nonneg (cost_nn ..) (local_nonneg ..))
    (local_nonneg ..),add_eq_zero_iff_of_nonneg (cost_nn ..) (local_nonneg ..),common_iff,
    and_assoc]

variable (h : weight φ = 1) (k : weight ψ = 1)
include h k
theorem unique_ray :
    energy A B φ ψ u = 0 ↔ ∃ c : ℂ, u = c • prepare A B φ ψ := by
  rw [zero_iff]
  constructor
  · rintro ⟨a,f,g⟩
    have e := (full_kernel A B u).mp a
    rw [e,forced _ _ _ _ _ h] at f
    rw [e,forced _ _ _ _ _ k] at g
    obtain ⟨c,t⟩ := (pin_product φ ψ _ h).mp ⟨f,g⟩
    exact ⟨c,e.trans ((congrArg (encode A B) t).trans (encode_smul ..))⟩
  rintro ⟨c,rfl⟩
  rw [prepare,← encode_smul,forced _ _ _ _ _ h,forced _ _ _ _ _ k]
  exact ⟨in_kernel A B _,(pin_product φ ψ _ h).mpr ⟨c,rfl⟩⟩

theorem ground :
    weight (prepare A B φ ψ) = 1 ∧ energy A B φ ψ (prepare A B φ ψ) = 0 := by
  constructor
  · rw [prepare,encode_weight,inputs_weight,h,k,one_mul]
  exact (unique_ray A B φ ψ _ h k).mpr ⟨1,(one_smul _ _).symm⟩

end ClockNetwork.Offset
