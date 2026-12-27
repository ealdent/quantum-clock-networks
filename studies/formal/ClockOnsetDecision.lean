import Formal.ClockOnsetContrast

/-!
Use the light normally in the middle interval and reverse it in
the first. At or beyond the cutoff always output zero. This is a
binary event, even though the reconstruction used a signed sum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past

open Arrangement

def event (s z r w x : ℝ) := if r < s then w-x else if r < z then x else 0

theorem ignore {s z r : ℝ} (h : s ≤ z) (p : z ≤ r) (w x : ℝ) : event s z r w x = 0 := by
  rw [event,if_neg (h.trans p).not_gt,if_neg p.not_gt]

theorem contrast (s z r w x y : ℝ) :
    event s z r w x - event s z r w y = sign s z r * (x-y) := by
  unfold event sign
  split_ifs <;> ring

variable {a t z : ℝ} {A : Type} [Fintype A] (R : Rule levels a A)
def rate (s z : ℝ) (g : A → ℝ) :=
  ∑ i, event s z (R.time i) (R.prob i) (g i)

theorem bias (s : ℝ) {g k : A → ℝ} {u v : ℝ → ℝ}
    (p : ∀ i, g i = R.prob i * u (R.time i))
    (q : ∀ i, k i = R.prob i * v (R.time i))
    (h : ∀ f, Limited (beats a) f →
      ∑ i, sign s z (R.time i) * (R.prob i * f (R.time i)) = f t / 1490)
    (l : Limited (beats a) u) (m : Limited (beats a) v) :
    rate R s z g - rate R s z k = (u t - v t) / 1490 := by
  rw [rate,rate,← sum_sub_distrib]
  simp only [contrast,p,q,← mul_sub]
  exact h _ (l.sub m)

end Past

end ClockNetwork.Onset
