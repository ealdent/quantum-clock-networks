import Formal.ClockEventRandom

/-!
For each nontrivial group size the randomized direct
offset test is optimal over all measurements passing
that size of test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : ZMod d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
variable (k : ℕ) (u : 0 < k) (v : k < d)
local notation "ρ" => fraction d k

theorem achieved (h : weight r = 1) :
    score L r (reportLag (rate L ε k) d X Y) = top L ε k := by
  have p := pos_d (d:=d)
  rw [score,top]
  simp only [reportLag,test_reads L r _ h,rule,point,if_true,mul_one,sum_const,card_univ,
    nsmul_eq_mul,all_real]
  field_simp
  ring

include b u v
theorem share : 0 ≤ rate L ε k ∧ rate L ε k ≤ 1 ∧ rate L ε k * fee L ρ ≤ ε := by
  have z := fee_pos L _ (spread_pos k u v)
  exact ⟨le_min zero_le_one (div_nonneg b z.le),min_le_left _ _,
    (le_div_iff₀ z).mp (min_le_right _ _)⟩

theorem meets : sizeTest L (reportLag (rate L ε k) d X Y) ε k := by
  obtain ⟨g,j,w⟩ := share L ε b k u v
  have z (i : ZMod d) : ∀ q, rule (rate L ε k) i q ∈ Set.Icc (0:ℝ) 1 := by
    intro q
    have e := valid_rule _ g j {i} q
    rw [← sum_rule,sum_singleton] at e
    exact e
  refine ⟨normalized _,fun i => ⟨test_effect _ (z i),test_sharp _ _⟩,fun S h => ?_⟩
  exact priced L ε _ g j S (by rwa [h])

include h d2 in
theorem with_size : IsGreatest {z | ∃ N, sizeTest L N ε k ∧ score L r N = z} (top L ε k) := by
  refine ⟨⟨_,meets L ε b k u v,achieved L r ε k h⟩,?_⟩
  rintro _ ⟨N,m,rfl⟩
  exact upper d2 L r h N ε b k u v m

end ClockNetwork.Event
