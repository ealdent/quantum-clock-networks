import Formal.ClockCensus

/-!
Measure the record experiment in the unique full-space ground state.
The order diagram is uniform and independent of the fair inputs.
We count ambiguous arrows against all valid underlying explanations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {q : ℕ} [NeZero q]

def measured (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q]
    {B : Type} [Fintype B] (F : Board (graph n) B)
    (P : (ZMod n → Bool) → Word (graph n) B → ℝ) :=
  ∑ p, ∑ y, Complex.normSq (Wall.state F (fair _) q p y) * P p y.2

variable (w : (n:ZMod q) ≠ 0)
include w

theorem base_average {B : Type} [Fintype B] (f : Policy (graph n) B) (Q : Word (graph n) B → ℝ) :
    (∑ y, Complex.normSq (Wall.ground f q y) * Q y.2) =
      (∑ a : Good f, Q a.val.2) / casesCount n := by
  rw [Wall.sum_on f w _ (fun a e => by simp [Wall.ground,Wall.flat,e])]
  have e (c : ZMod q) (u : Good f) :
      Complex.normSq (Wall.ground f q (Wall.put c u.val)) * Q (Wall.put c u.val).2 =
      Complex.normSq (Wall.base q) * (1 / (casesCount n:ℝ)) * Q u.val.2 := by
    rw [Wall.ground,Wall.flat,if_pos (Wall.placed f w c u),
      Complex.normSq_mul,level_sq,state_count]
    rfl
  simp only [e,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum,← mul_assoc,
    Wall.scale,one_mul,div_eq_mul_inv]
  exact mul_comm ..

theorem averaged {B : Type} [Fintype B] (F : Board (graph n) B)
    (p : ZMod n → Bool) (Q : Word (graph n) B → ℝ) :
    (∑ y, Complex.normSq (Wall.state F (fair _) q p y) * Q y.2) =
      (∑ z, μ p * Q (answer (track n) (run F p) z).val.2) / casesCount n := by
  have h (y : Wall.Space n q B) :
      Complex.normSq (Wall.state F (fair _) q p y) * Q y.2 =
        μ p * (Complex.normSq (Wall.ground (run F p) q y) * Q y.2) := by
    rw [Wall.branch,Complex.normSq_mul,mul_assoc]; rfl
  have e : (∑ a : Good (run F p), Q a.val.2) =
      ∑ z, Q (answer (track n) (run F p) z).val.2 :=
    (Equiv.sum_comp (refit (track n) (run F p)).symm
      (fun a : Good (run F p) => Q a.val.2)).symm
  simp only [h,← mul_sum]
  rw [base_average w (run F p),e,mul_div_assoc]

theorem sample_board {B : Type} [Fintype B] (F : Board (graph n) B)
    (P : (ZMod n → Bool) → Word (graph n) B → ℝ) :
    measured n q F P =
      mean n (fun z => ∑ p, μ p * P p (answer (track n) (run F p) z).val.2) := by
  rw [measured,mean]
  conv_rhs => lhs; rw [sum_comm]
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  exact (averaged w F p (P p)).trans (div_eq_mul_inv ..)

theorem expand (P : (ZMod n → Bool) → Word (graph n) Bool → ℝ) :
    measured n q (parity (graph n)) P =
      mean n (fun z => ∑ p, μ p * P p (history (track n) z p)) :=
  sample_board w (parity (graph n)) P

omit w [NeZero q] [Fact (2 < n)] in
theorem inputs_total : (∑ p : ZMod n → Bool, μ p) = 1 := init_unit _

theorem calibrated (L : ℕ → ℝ) :
    measured n q (parity (graph n)) (fun _ x => L (active x).card) =
      (L 0 + ∑ k ∈ range n, k * L k) / Circle.multiplicity n := by
  rw [expand w,← census]
  unfold mean
  congr 1
  apply sum_congr rfl
  intro z _
  have a (p : ZMod n → Bool) : active (history (track n) z p) = active z.val.2 := by
    ext i; rw [mem_active,mem_active]; exact (shape ..).1 i
  simp only [a,← sum_mul,inputs_total,one_mul,lengthOf]

def unclear (p : ZMod n → Bool) (x : Word (graph n) Bool) :=
  ∑ d : Bool, ∑ j, if sees x j (prev d j) ∧ candidate p (sent x) j (prev d j) then (1:ℝ) else 0

theorem population_loss : measured n q (parity (graph n)) unclear < 2 := by
  have h (z : Pattern (graph n)) (p : ZMod n → Bool) :
      unclear p (history (track n) z p) = disputed z p := by
    simp only [unclear,disputed,uncertain,(shape (track n) z p).2]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> rfl
  rw [expand w,mean]
  simp only [h]
  have s : Fintype.card (Pattern (graph n)) = casesCount n :=
    (count_via (fixed (graph n)) (Equiv.refl _)).symm.trans (pattern_count n)
  have a : 0 < casesCount n := by rw [← pattern_count]; exact count_pos _
  haveI : Nonempty (Pattern (graph n)) := Fintype.card_pos_iff.mp (s ▸ a)
  rw [div_lt_iff₀ (show 0 < (casesCount n:ℝ) by exact_mod_cast a)]
  have b := sum_lt_sum_of_nonempty (univ_nonempty (α:=Pattern (graph n))) (fun z _ => two_arrows z)
  rwa [sum_const,card_univ,s,nsmul_eq_mul,mul_comm] at b

end ClockNetwork.Records
