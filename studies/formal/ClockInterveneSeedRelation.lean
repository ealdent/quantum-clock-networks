import Formal.ClockInterveneSeedSweep

/-! If the number of samples exceeds twice the number of possible frequencies, the sweep obeys a common linear recurrence. The estimate below uses the value at its largest coefficient. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
variable [Fintype A] [Fintype B] [Fintype O]

def relation (l : ℕ) (p : ℕ → ℝ) :=
  ∃ (a : Fin l → ℂ) (j : Fin l), 0 < ‖a j‖ ∧ (∀ i, ‖a i‖ ≤ ‖a j‖) ∧
    ∀ n : ℕ, ∑ i, a i * (p (n+i.val):ℂ) = 0

theorem recurrence {H : A → ℝ} {F : B → ℝ} {S : Table (A × B)} {k l : ℕ}
    (s : State S) (h : Invariant (sumLaw H F) S) (c : costAtMost S k) (lt : k < l)
    (t : ℝ) (T : Detector (A × B) O) (o : O) :
    relation l (sweep H t S T o) := by
  let z := fun g : ↥(used H S) => Pulse.wave (t * g.val)
  obtain ⟨a,j,u,v,e⟩ := Harmonics.dependence z (lt_of_le_of_lt (few h c) lt)
  refine ⟨a,j,u,v,fun n => ?_⟩
  simp only [expanded H t s,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  by_cases g : S x y = 0
  · simp [g]
  let r : ↥(used H S) := ⟨_,present H S g⟩
  have d := e (fun w => if r = w then 1 else 0) n
  simp only [Harmonics.signal,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true] at d
  simp only [← mul_assoc,← sum_mul]
  exact mul_eq_zero_of_left (mul_eq_zero_of_left d _) _

theorem center {p : ℕ → ℝ} (h : relation m p) [NeZero m] (b : ∀ n, 0 ≤ p n) :
    ∃ j : Fin m, 2 * p m ≤ ∑ i : Fin m, p (m-j.val+i.val) := by
  obtain ⟨a,j,u,v,e⟩ := h
  refine ⟨j,?_⟩
  let n := m-j.val
  have at_j : n+j.val = m := by unfold n; omega
  have z : (∑ i ∈ univ.erase j, a i * (p (n+i.val):ℂ)) =
      -(a j * (p m:ℂ)) := by
    rw [sum_erase_eq_sub (mem_univ j),e,zero_sub,at_j]
  have r : p m ≤ ∑ i ∈ univ.erase j, p (n+i.val) := by
    apply le_of_mul_le_mul_left _ u
    calc
      _ = ‖-(a j * (p m:ℂ))‖ := by simp [abs_of_nonneg (b _)]
      _ ≤ _ := by
        rw [← z,mul_sum]
        apply le_trans (norm_sum_le _ _)
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (b _)]
        exact mul_le_mul_of_nonneg_right (v i) (b _)
  change 2*p m ≤ ∑ i : Fin m, p (n+i.val)
  rw [← add_sum_erase _ _ (mem_univ j),at_j]
  linarith

theorem necessary_bound {p g : ℕ → ℝ} (h : relation m p) [NeZero m]
    (b : ∀ n, 0 ≤ p n) {ε : ℝ} (e : ∀ n, 0 < n → n < m+m → |p n - g n| ≤ ε) :
    ∃ j : Fin m, 2 * g m - ∑ i : Fin m, g (m-j.val+i.val) ≤ m * ε := by
  obtain ⟨j,k⟩ := center h b
  refine ⟨j,?_⟩
  let n := m-j.val
  have u : n+j.val = m := by unfold n; omega
  have y : ∑ i ∈ univ.erase j, (p (n+i.val) - g (n+i.val)) ≤
      (m-1:ℝ) * ε := by
    calc
      _ ≤ ∑ _ ∈ univ.erase j, ε :=
        sum_le_sum fun i _ => (abs_le.mp (e _ (by unfold n; omega) (by unfold n; omega))).2
      _ = _ := by
        simp [card_erase_of_mem,Nat.cast_sub (show 1 ≤ m by omega)]
  rw [sum_sub_distrib,sum_erase_eq_sub (mem_univ j),sum_erase_eq_sub (mem_univ j),u] at y
  have t := (abs_le.mp (e m (by omega) (by omega))).1
  unfold n at y
  linarith

end Seed
end Decision

end ClockNetwork.Intervene.Visibility
