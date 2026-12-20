import Formal.ClockOnsetTwins

/-!
Calibrate the earlier event without a comparison input. On every
normalized encoded state it adds a fixed known offset and reduces
the target probability by exactly a factor of 1490.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {A Y : Type} [Fintype A] [Fintype Y] {a t z : ℝ}
namespace Arrangement
variable (P : Arrangement a t z A Y)

theorem offset :
    ∑ i, (if P.rule.time i < P.split then P.rule.prob i else 0) = 744/1490 := by
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  have e (i : A) : ¬ P.rule.time (.inl i) < P.split := (P.middle i).not_gt
  have g (i : Y) : P.rule.time (.inr (some i)) < P.split := P.first i
  have r : ¬ P.rule.time (.inr none) < P.split := (P.sep.trans P.order).not_gt
  simp only [if_neg (e _),if_pos (g _),if_neg r,sum_const_zero,zero_add]
  change ∑ i, ((744/745)*P.D.prob i)/2 = _
  rw [← sum_div,← mul_sum,P.D.total]
  norm_num

theorem noisy {f : ℝ → ℝ} (h : Limited (beats a) f) :
    rate P.rule P.split z (fun i => P.rule.prob i * f (P.rule.time i)) =
      (744 + f t)/1490 := by
  have m (r w x : ℝ) : event P.split z r w x =
      (if r < P.split then w else 0) + sign P.split z r * x := by
    unfold event sign
    split_ifs <;> ring
  simp only [rate,m,sum_add_distrib,P.offset,P.read h,add_div]

open Stationary Reservoir
theorem calibrated {X L : Type} [Fintype X] [Fintype L] {b e : ℝ} {F K : Operator X}
    {B : Bands K levels} {M : L → Operator X} {T : (A ⊕ Option Y) × L → Operator (X × Fin 28)}
    (g : SymmetricOp K) (m : POVM M) (o : Reports P.rule F B b M T)
    {u : X → ℂ} (p : Eigen F e u) (n : weight u = 1) (k : L) :
    accepted P.rule P.split z k T (mark B u) =
      (744 + mean (M k) (flow B a b t u))/1490 := by
  rw [count_accept _ P.sep g m o p n]
  simp only [o e u p]
  exact P.noisy (clock_frequency B (m.1 k).1 u a b)

end Arrangement

end Past

end ClockNetwork.Onset
