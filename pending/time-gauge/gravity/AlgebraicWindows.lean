import KernelControlWindows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Arbitrarily many disjoint smooth windows on the three-torus

The periodic coordinate (d+1) cos(x₀) attains every integer from 0 to d.
Each cutoff is supported within distance strictly less than 1/2 of its
integer, with a smaller bump on the plateau.
-/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler

private def profile (f : R) (u c : ℝ) : R :=
  ⟨fun x => Real.smoothTransition (c - 16 * (eval x f - u)^2),
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (((smooth f).sub contDiff_const).pow 2))),
    fun i x => congrArg (fun z => Real.smoothTransition (c - 16 * (z - u)^2)) (periodic f i x)⟩

private theorem narrow {f : R} {u : ℝ} {x : Point} (h : eval x (profile f u 2) ≠ 0) :
    u - 1/2 < eval x f ∧ eval x f < u + 1/2 := by
  have e : 0 < 2 - 16 * (eval x f - u)^2 :=
    lt_of_not_ge fun p => h (Real.smoothTransition.zero_of_nonpos p)
  constructor <;> nlinarith [sq_nonneg (eval x f - u + 1/2), sq_nonneg (eval x f - u - 1/2)]

theorem windows (d : ℕ) : ∃ B b : Fin (d+1) → R,
    (∀ i, b i * B i = B i) ∧ (∀ i j, i ≠ j → b i * b j = 0) ∧
    (∀ i, 0 < avg (B i ^ 2)) := by
  let f := ((d : ℝ) + 1) • cs 0
  refine ⟨fun i => profile f i.val 1, fun i => profile f i.val 2, ?_, ?_, ?_⟩
  · intro i
    apply eval_ext
    intro x
    rw [map_mul]
    by_cases h : 1 - 16 * (eval x f - (i.val:ℝ))^2 ≤ 0
    · have e : eval x (profile f i.val 1) = 0 := Real.smoothTransition.zero_of_nonpos h
      rw [e,mul_zero]
    have e : eval x (profile f i.val 2) = 1 := Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2 - 16 * (eval x f - (i.val:ℝ))^2 by linarith)
    rw [e,one_mul]
  · intro i j hij
    apply eval_ext
    intro x
    rw [map_mul,map_zero]
    by_contra h
    obtain ⟨hi,hj⟩ := not_or.mp (mt mul_eq_zero.mpr h)
    have a := narrow hi
    have b := narrow hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have e : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have e : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  · intro i
    have hp : 0 < (d:ℝ)+1 := by positivity
    have he : (i.val:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast i.isLt.le
    let x : Point := fun _ => Real.arccos (i.val / ((d:ℝ)+1))
    have hx : eval x f = (i.val:ℝ) := by
      rw [map_smul,smul_eq_mul,cs_eval,Real.cos_arccos
        (by exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity))
        ((div_le_one hp).mpr he),mul_div_cancel₀ _ hp.ne']
    refine avg_pos_of_point _ (fun y => by rw [map_pow]; exact sq_nonneg _) x ?_
    have e : eval x (profile f i.val 1) = 1 := Real.smoothTransition.one_of_one_le
      (show 1 ≤ 1 - 16 * (eval x f - (i.val:ℝ))^2 by simp [hx])
    rw [map_pow,e,one_pow]
    exact zero_lt_one

#print axioms windows
end ADM.Quantum.Algebraic
