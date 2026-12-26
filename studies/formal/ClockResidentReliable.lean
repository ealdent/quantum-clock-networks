import Formal.ClockResidentNoise

/-! If the proposed new answer can also be read correctly elsewhere
on the lit half, its two amplitudes have disjoint support. This gives
a stronger and still sharp relation for nonzero rejection. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset
variable {R : Type} [Fintype R] (P : Pages R)

def answer (r : R) := P.off r + P.lit r

theorem disjoint (h : balanced P) (p : R → Bool) (hp : accuracy P p = 1) (r : R) :
    P.off r = 0 ∨ P.lit r = 0 := by
  have n : (∑ s, miss P p s) = 0 := by
    unfold accuracy at hp
    linarith [hit_total P h p]
  have nn (s : R) (_ : s ∈ (univ : Finset R)) : 0 ≤ miss P p s := by
    unfold miss
    split <;> exact Complex.normSq_nonneg _
  have k := (sum_eq_zero_iff_of_nonneg nn).mp n r (mem_univ _)
  cases t : p r <;> simp [miss,t] at k <;> simp [k]

theorem reliable (h : balanced P) (p g : R → Bool) (hp : accuracy P p = 1) :
    (2 * guess P g - 1)^2 + (1 - 3 * reject P)^2 ≤ 1 := by
  have size (r : R) :
      Complex.normSq (answer P r) = Complex.normSq (P.off r) + Complex.normSq (P.lit r) := by
    rcases disjoint P h p hp r with t | t <;> simp [answer,t]
  have diff (r : R) :
      cross (P.dark r) (answer P r) = Complex.normSq (P.dark r) +
      (Complex.normSq (P.off r) + Complex.normSq (P.lit r)) - Complex.normSq (residual P r) := by
    rw [← size]
    change _ = _ + _ - Complex.normSq (P.dark r - answer P r)
    simp [cross,Complex.normSq_apply,Complex.mul_re]
    ring
  have q : (∑ r, cross (P.dark r) (answer P r)) = 4 - 12 * reject P := by
    unfold reject
    simp only [diff,sum_sub_distrib,sum_add_distrib]
    unfold balanced at h
    unfold Law.mass at h ⊢
    linarith [h.1,h.2]
  have v : (∑ r, cross (P.dark r) (answer P r))^2 +
      ((∑ r, rightAt P g r) - ∑ r, wrongAt P g r)^2 ≤
      ((∑ r, rightAt P g r) + ∑ r, wrongAt P g r)^2 := by
    apply Trace.disc
    intro a b
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have k := Trace.sides (fun t => if t then answer P r else P.dark r) (g r) True a b
    cases e : g r <;> simpa [wrongAt,rightAt,e,size] using k
  rw [q,all_errors P h g,show (∑ r, rightAt P g r) = 4 * guess P g from by unfold guess; ring] at v
  linarith

theorem third (h : balanced P) (p g : R → Bool) (hp : accuracy P p = 1)
    (hg : guess P g = 1) : reject P = 1/3 := by
  have k := reliable P h p g hp
  rw [hg] at k
  nlinarith

end ClockNetwork.Resident.Ring.Cell
