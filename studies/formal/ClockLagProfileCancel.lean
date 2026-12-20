import Formal.ClockLagProfileScale

/-!
A rectangular array of nonnegative integer weights rules out any successful test with bounded port count and deficit degree. Only one positive weight per row is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagProfile
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LagShape (Domain Level Test Least Rate)
open LotList (row moment)
open scoped Real
variable {a e m n k N D : ℕ} {δ t p u : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def Cancels (W : Fin 4 → Fin m → ℕ) (D k : ℕ) :=
  (∀ i, ∃ j, 0 < W i j) ∧ ∀ a e : ℕ, a ≤ e → e ≤ 2*a → a ≤ D → e ≤ k →
    moment W a e 0 + moment W a e 2 = moment W a e 1 + moment W a e 3

theorem balance (d : Cancels W D k) (δ : ℝ) (w : Level n k f) (b : n ≤ 2*D+4) :
    row W δ f 0 + row W δ f 2 = row W δ f 1 + row W δ f 3 := by
  induction w with
  | @one c a e z m h q r p =>
    simp only [LotList.eval,← mul_add,← Nat.cast_add,d.2 a e h q (by omega) p]
  | add _ _ r s =>
    rw [LotList.linear,LotList.linear,LotList.linear,LotList.linear]
    linarith only [r d b,s d b]

theorem exclude (d : Cancels W D k) (b : n ≤ 2*D+4) :
    ¬ Test family (ratios m) n k := by
  rintro ⟨f,w,r⟩
  have q (i : Fin 4) : 0 < skew (population i) * row W (1/64) f i := by
    have g (j : Fin m) : 0 < skew (population i) * f (population i) (1/64 * 2^j.val) :=
      r _ (listed i).1 _ (Set.mem_range_self j)
    rw [LotList.row,mul_sum]
    refine sum_pos' (fun j _ => ?_) ?_
    · rw [mul_left_comm]
      exact mul_nonneg (Nat.cast_nonneg _) (g j).le
    obtain ⟨j,y⟩ := d.1 i
    exact ⟨j,mem_univ _,by rw [mul_left_comm];exact mul_pos (by exact_mod_cast y) (g j)⟩
  have eq := balance d (1/64) w b
  have a := q 0
  have h := q 1
  have c := q 2
  have e := q 3
  rw [show population 2 = 3/10 from rfl] at c
  rw [show population 3 = 3/5 from rfl] at e
  norm_num [SevenSteps.population,PortPoly.skew,PortPoly.overlap] at a h c e
  linarith

theorem block (d : Cancels W k k) : ¬ Test family (ratios m) n k := by
  intro h
  exact exclude d (by omega) (LagShape.compact_test h)

end ClockNetwork.LagProfile
