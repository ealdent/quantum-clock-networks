import SliceWeylPadEnergy

/-! # A uniform linear energy budget for the neutral reference occupations -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- A common bound for the reference and every selected charge at fixed order and alphabet. -/
def padBudget (m : ℕ) (s : Finset Momentum) : ℝ :=
  1 + ∑ D ∈ s, ∑ j : Fin 3, ∑ i ∈ Finset.range m,
    |(weights m (spacing m) (i+1) : ℝ)| *
      (4 * ((spacing m / (i+1) : ℕ) : ℝ) + 2 * |(D j:ℝ)|)

theorem padBudget_pos (m : ℕ) (s : Finset Momentum) : 0 < padBudget m s := by
  unfold padBudget
  positivity

namespace Pad

private theorem entry_bound (w n : ℤ) (active : Prop) [Decidable active] :
    |(entry w n active:ℝ)| ≤ |(n:ℝ)| := by
  unfold entry
  split <;> split <;> simp

private theorem sqrt_est (l : ℝ) (hl : 0 ≤ l) (x : ℝ) :
    Real.sqrt (l^2 + x^2) ≤ l + |x| := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_abs x, mul_nonneg hl (abs_nonneg x)]⟩

theorem copies_bound {R : ℕ} (hR : 0 < R) (D : ℕ) (j : Fin 3) (w n : ℤ)
    (active : Prop) [Decidable active] :
    energy (copies (D*R) j w n active) ≤
      |(w:ℝ)| * (4*(D:ℝ) + 2*|(n:ℝ)|) * (R:ℝ) := by
  rw [copies_energy,Nat.cast_mul,mul_assoc |(w:ℝ)|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have he := sqrt_est ((D:ℝ)*R) (by positivity) (entry w n active)
  have ha := entry_bound w n active
  have hb := mul_le_mul_of_nonneg_left hr (abs_nonneg (n:ℝ))
  linarith only [he,ha,hb]

theorem blocks_bound (m : ℕ) (s : Finset Momentum) (R : ℕ) (hR : 0 < R)
    (f : Momentum → Prop) [DecidablePred f] :
    energy (blocks m R s f) ≤ padBudget m s * (R:ℝ) := by
  unfold padBudget
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Nat.cast_nonneg R))
  simp only [blocks,map_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun i _ => copies_bound hR _ _ _ _ _

end Pad

theorem pad_bound (m : ℕ) (s : Finset Momentum) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ P, total (pad m R s P) ≤ C * (R:ℝ) :=
  ⟨padBudget m s, padBudget_pos m s, fun R hR P =>
    Pad.blocks_bound m s R hR (fun D => D = P)⟩

theorem basePad_bound (m : ℕ) (s : Finset Momentum) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → basePad m R s ≤ C * (R:ℝ) :=
  ⟨padBudget m s, padBudget_pos m s, fun R hR =>
    Pad.blocks_bound m s R hR (fun _ => False)⟩

#print axioms Pad.blocks_bound
#print axioms pad_bound
#print axioms basePad_bound
end ADM.Slice.Tidal.Fock.Reserve
