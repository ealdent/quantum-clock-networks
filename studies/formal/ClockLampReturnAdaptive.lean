import Formal.ClockLampReturnQuery

/-!
Adaptive binary questions accumulate at most one unit of
probability error per query. Aborting and randomizing
the final guess are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Selection Reservoir
variable {ε τ : ℝ} {I : Type} [Fintype I]

namespace Plan

theorem total (D : Plan a I) (t : ℝ) : ∑ i, D.chance t i ≤ 1 := by
  induction D with
  | report w _ g => exact g
  | ask p y n f g =>
    simp only [chance,sum_add_distrib,← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left f (p.valid t).1)
      (mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (p.valid t).2))).trans_eq (by ring)

theorem valid (D : Plan a I) (t : ℝ) (i : I) : D.chance t i ∈ Set.Icc (0:ℝ) 1 := by
  have b (j : I) : 0 ≤ D.chance t j := by
    induction D with
    | report w h _ => exact h j
    | ask p y n f g =>
      exact add_nonneg (mul_nonneg (p.valid t).1 f) (mul_nonneg (sub_nonneg.mpr (p.valid t).2) g)
  exact ⟨b i,(single_le_sum (fun k _ => b k) (mem_univ i)).trans (D.total t)⟩

theorem branch {p q l r u v d : ℝ}
    (w : q ∈ Set.Icc (0:ℝ) 1) (f : u ∈ Set.Icc (0:ℝ) 1) (g : v ∈ Set.Icc (0:ℝ) 1)
    (k : |q-p| ≤ ε) (b : |l-u| ≤ d) (c : |r-v| ≤ d) :
    |q*l + (1-q)*r - (p*u + (1-p)*v)| ≤ d + ε := by
  have h : |u-v| ≤ 1 := abs_le.mpr ⟨by linarith [g.2,f.1],by linarith [f.2,g.1]⟩
  rw [show q*l + (1-q)*r - (p*u + (1-p)*v) =
    (q*(l-u)+(1-q)*(r-v))+(q-p)*(u-v) by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul,abs_mul,abs_of_nonneg w.1,abs_of_nonneg (sub_nonneg.mpr w.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left b w.1)
      (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr w.2))).trans_eq (by ring)
  rw [abs_mul]
  exact (mul_le_mul k h (abs_nonneg _) ((abs_nonneg _).trans k)).trans_eq (mul_one _)

theorem adaptive (D : Plan a I) (e : 0 < ε) (q : Near a ε τ) (i : I) (t : ℝ) (j : ℕ) :
    |D.chance (t+j*τ) i - D.chance t i| ≤ D.depth*(j*ε) := by
  induction D with
  | report => simp [depth,chance]
  | ask p y n f g =>
    rw [depth,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have m : 0 ≤ j*ε := by positivity
    exact branch (p.valid _) (y.valid _ _) (n.valid _ _) (p.multiple e q t j)
      (f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) m))
      (g.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) m))

end Plan

end ClockNetwork.LampReturn
