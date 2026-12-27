import Frontiers.path_capacity.extensions.PathSampling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! For a homogeneous orbit it suffices to know the small-step speed.
Subdivide a positive interval into equal pieces. The triangle inequality
gives the upper bound, while partitions of the full interval give sharpness. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {d : ℕ} [NeZero d] (R : Source Interval d) (a : ℝ → ℝ)
    (step : ∀ x y : Interval, turn (R.state x) (R.state y) = a (y.val - x.val))

theorem gap (x y : Interval) (k : x ≤ y) (n : ℕ) (i : Fin (n+1)) (hn : 0 < n) :
    x.val + (i.val:ℝ) * ((y.val-x.val)/n) ∈ Interval := by
  have h := div_nonneg (sub_nonneg.mpr (show x.val ≤ y.val from k)) (Nat.cast_nonneg n)
  constructor
  · exact add_nonneg x.property.1 (mul_nonneg (Nat.cast_nonneg _) h)
  · have q := mul_le_mul_of_nonneg_right
      (show (i.val:ℝ) ≤ n by exact_mod_cast Nat.le_of_lt_succ i.isLt) h
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at q
    linarith [y.property.2]

include step in
theorem split_steps (x y : Interval) (k : x ≤ y) (n : ℕ) (hn : 0 < n) :
    turn (R.state x) (R.state y) ≤ n * a ((y.val-x.val)/n) := by
  let s := (y.val-x.val)/n
  let t : Fin (n+1) → Interval := fun i => ⟨_,gap x y k n i hn⟩
  have u : t 0 = x := Subtype.ext (by simp [t])
  have v : t (Fin.last n) = y := Subtype.ext (by
    simp only [t,Fin.val_last,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    ring)
  have m (i : Fin (n+1)) : turn (R.state x) (R.state (t i)) ≤ i.val * a s := by
    induction i using Fin.induction with
    | zero => simp [u,turn_self (R.ps _) (R.tr _)]
    | succ i ih =>
      have b := turn_triangle (R.ps x) (R.ps (t i.castSucc)) (R.ps (t i.succ))
        (R.tr x) (R.tr _) (R.tr _)
      have r : (t i.succ).val - (t i.castSucc).val = s := by
        simp only [t,Fin.val_succ,show i.castSucc.val = i.val from rfl,Nat.cast_add,Nat.cast_one,s]
        ring
      rw [step (t i.castSucc),r] at b
      refine b.trans ?_
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add_right ih _
  simpa only [v,Fin.val_last] using m (Fin.last n)

omit [NeZero d] in
theorem gaps (n : ℕ) (i : Fin n) :
    (dates n i.succ).val - (dates n i.castSucc).val = 1/(n:ℝ) := by
  simp only [dates,Fin.val_succ,show i.castSucc.val = i.val from rfl,Nat.cast_add,Nat.cast_one,← sub_div]
  ring

omit [NeZero d] in
include step in
theorem lower {L : ℝ} (h : R.budget L) (n : ℕ) : n * a (1/n) ≤ L := by
  have k := h n (dates n) (ordered n)
  have e (i : Fin n) : angle (R.sample (dates n)) i.castSucc i.succ = a (1/n) :=
    (step _ _).trans (congrArg a (gaps n i))
  simpa only [PathCode.cost,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using k

end
end PathClock
