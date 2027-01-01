import KernelControlWindows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Arbitrarily many disjoint smooth windows on the three-torus

The coordinate can be chosen to meet each window where a selected lapse is nonzero.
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

private theorem from_profile (d : ℕ) (N f : R)
    (h : ∀ i : Fin (d+1), ∃ x : Point, eval x f = (i.val:ℝ) ∧ eval x N ≠ 0) : ∃ B b : Fin (d+1) → R,
    (∀ i, b i * B i = B i) ∧ (∀ i j, i ≠ j → b i * b j = 0) ∧
    (∀ i, 0 < avg ((N * B i)^2)) := by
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
    obtain ⟨x,hx,hn⟩ := h i
    refine avg_pos_of_point _ (fun y => by rw [map_pow]; exact sq_nonneg _) x ?_
    have e : eval x (profile f i.val 1) = 1 := Real.smoothTransition.one_of_one_le
      (show 1 ≤ 1 - 16 * (eval x f - (i.val:ℝ))^2 by simp [hx])
    rw [map_pow,map_mul,e,mul_one]
    exact sq_pos_of_ne_zero hn

theorem weighted_windows (d : ℕ) {N : R} (hn : N ≠ 0) : ∃ B b : Fin (d+1) → R,
    (∀ i, b i * B i = B i) ∧ (∀ i j, i ≠ j → b i * b j = 0) ∧
    (∀ i, 0 < avg ((N * B i)^2)) := by
  by_cases ha : ∀ x, eval x N ≠ 0
  · let f := ((d : ℝ) + 1) • cs 0
    apply from_profile d N f
    intro i
    have hp : 0 < (d:ℝ)+1 := by positivity
    have he : (i.val:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast i.isLt.le
    let x : Point := fun _ => Real.arccos (i.val / ((d:ℝ)+1))
    have hx : eval x f = (i.val:ℝ) := by
      rw [map_smul,smul_eq_mul,cs_eval,Real.cos_arccos
        (by exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity))
        ((div_le_one hp).mpr he),mul_div_cancel₀ _ hp.ne']
    exact ⟨x,hx,ha x⟩
  push Not at ha
  obtain ⟨y,hy⟩ := ha
  obtain ⟨z,hz⟩ : ∃ x, eval x N ≠ 0 := by
    by_contra! e
    exact hn (eval_ext (fun x => (e x).trans (map_zero _).symm))
  let f : R := (((d:ℝ)+1)/eval z N) • N - 1
  have fy : eval y f = -1 := by simp only [f,map_sub,map_smul,smul_eq_mul,hy,mul_zero,map_one,zero_sub]
  have fz : eval z f = d := by
    unfold f
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz,map_one,
      add_sub_cancel_right]
  apply from_profile d N f
  intro i
  have e : (i.val:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hv := intermediate_value_univ y z (smooth f).continuous
  rw [fy,fz] at hv
  obtain ⟨x,hx⟩ := hv (show (i.val:ℝ) ∈ Set.Icc (-1:ℝ) d from
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],e⟩)
  refine ⟨x,hx,?_⟩
  intro hx0
  change eval x f = (i.val:ℝ) at hx
  simp only [f,map_sub,map_smul,smul_eq_mul,hx0,mul_zero,map_one] at hx
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem windows (d : ℕ) : ∃ B b : Fin (d+1) → R,
    (∀ i, b i * B i = B i) ∧ (∀ i j, i ≠ j → b i * b j = 0) ∧
    (∀ i, 0 < avg (B i ^ 2)) := by
  simpa only [one_mul] using weighted_windows d (N := 1) one_ne_zero

#print axioms weighted_windows

#print axioms windows
end ADM.Quantum.Algebraic
