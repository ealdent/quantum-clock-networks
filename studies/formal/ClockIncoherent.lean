import Formal.ClockPassage

/-!
A uniform witness of coherence. Resolving even just the number of
occupied clocks costs at least one unit of energy in any normalized
ensemble. It preserves every joint reading and conditional spin matrix.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)

def fee (u : Base n B → Spin A D) (a b : Base n B) (m : Mask) :=
  if Link2 f a b m then weight (u b - pulse l r m (u a)) else 0

theorem fee_nn (u : Base n B → Spin A D) (a b : Base n B) (m : Mask) :
    0 ≤ fee l r f u a b m := by unfold fee; split <;> [exact positive _; exact le_rfl]

variable [Fintype B]

theorem sharp_count (u : Base n B → Spin A D) (k : ℕ)
    (e : ∀ a, depth a ≠ k → u a = 0) :
    power u ≤ energy l r f u := by
  let charge (a b : Base n B) (m : Mask) :=
    if k = 0 then fee l r f u a b m else fee l r f u b a m
  have nn (a b : Base n B) (m : Mask) : 0 ≤ charge a b m := by
    unfold charge; split <;> exact fee_nn ..
  have sum : energy l r f u =
      ∑ a, (penalty2 f a * weight (u a) + ∑ b, ∑ m, charge a b m) := by
    rw [sum_add_distrib,energy,form]
    by_cases p : k = 0
    · simp only [charge,if_pos p,fee]
    simp only [charge,if_neg p,fee]
    exact congrArg (_ + ·) sum_comm
  rw [sum]
  apply sum_le_sum
  intro a _
  have t := mul_nonneg (penalty2_nn f a) (positive (u a))
  have z : 0 ≤ ∑ b, ∑ m, charge a b m :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn ..
  by_cases v : Valid f a.1.1 a.1.2
  · apply le_add_of_nonneg_of_le t
    by_cases p : depth a = k
    · subst k
      obtain ⟨b,m,h,d⟩ := touches f a v
      have q : weight (u a) = charge a b m := by
        unfold charge
        by_cases g : depth a = 0
        · rw [if_pos g] at h
          rw [if_pos g,fee,if_pos h,e b d,zero_sub,← pulse_norm l r m (u a)]
          simp [weight]
        rw [if_neg g] at h
        rw [if_neg g,fee,if_pos h,e b d,pulse_zero,sub_zero]
      rw [q]
      exact (single_le_sum (fun m _ => nn a b m) (mem_univ m)).trans
        (single_le_sum (fun b _ => sum_nonneg (s:=univ) fun m _ => nn a b m) (mem_univ b))
    rw [e a p,(trivial_iff _).mpr rfl]; exact z
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (positive _) (defect f a v)) z

variable {X : Type} [Fintype X]

def resolve (read : Base n B → X) (u : Base n B → Spin A D) (c : X) (a : Base n B) :=
  if c = read a then u a else 0

theorem same_power (read : Base n B → X) (u : Base n B → Spin A D) :
    ∑ c, power (resolve read u c) = power u := by
  unfold power
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp [resolve,apply_ite weight,(trivial_iff _).mpr rfl]

omit [Fintype A] [Fintype D] in
theorem same_data (read : Base n B → X) (u : Base n B → Spin A D)
    (P : ℕ → ℕ → ℝ) (s t : A × D) :
    ∑ c, reduce (resolve read u c) P s t = reduce u P s t := by
  unfold reduce
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (read a) (mem_univ _)]
  · simp [resolve]
  intro c _ h; simp [resolve,h]

theorem resolved_cost (read : Base n B → X) (decode : X → ℕ)
    (k : ∀ a, decode (read a) = depth a)
    (u : Base n B → Spin A D) (h : power u = 1) :
    1 ≤ ∑ c, energy l r f (resolve read u c) := by
  rw [← h,← same_power read]
  apply sum_le_sum
  intro c _
  exact sharp_count l r f _ (decode c) (fun a p => if_neg (by rintro rfl; exact p (k a).symm))

end ClockNetwork.Hands
