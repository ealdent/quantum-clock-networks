import GowdyModeBase

/-! # Global symplectic evolution on the positive areal half-line -/
noncomputable section
namespace ADM.Gowdy
open Set
open scoped ContDiff
set_option maxHeartbeats 900000

variable {k t s : ℝ}

theorem Mode.smooth (f : Mode k) :
    ContDiffOn ℝ ∞ f.q (Ioi 0) ∧ ContDiffOn ℝ ∞ f.p (Ioi 0) := by
  have hq : DifferentiableOn ℝ f.q (Ioi 0) :=
    fun _ ht => (f.dq ht).differentiableAt.differentiableWithinAt
  have hp : DifferentiableOn ℝ f.p (Ioi 0) :=
    fun _ ht => (f.dp ht).differentiableAt.differentiableWithinAt
  have H (n : ℕ) : ContDiffOn ℝ n f.q (Ioi 0) ∧ ContDiffOn ℝ n f.p (Ioi 0) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero, contDiffOn_zero]
      exact ⟨hq.continuousOn, hp.continuousOn⟩
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨⟨hq, by simp, ?_⟩, ⟨hp, by simp, ?_⟩⟩
      · exact (ih.2.fun_div contDiffOn_id (fun _ hx => ne_of_gt hx)).congr
          (fun _ hx => (f.dq hx).deriv)
      · exact ((contDiffOn_const (c := -k^2) |>.mul contDiffOn_id).mul ih.1).congr
          (fun _ hx => (f.dp hx).deriv)
  exact ⟨contDiffOn_infty.mpr (fun n => (H n).1), contDiffOn_infty.mpr (fun n => (H n).2)⟩

theorem Mode.wronskian (f g : Mode k) (ht : 0 < t) :
    f.q t * g.p t - f.p t * g.q t = f.q 1 * g.p 1 - f.p 1 * g.q 1 := by
  let W := fun r => f.q r * g.p r - f.p r * g.q r
  have hw (r : ℝ) (hr : 0 < r) : HasDerivAt W 0 r := by
    have h := ((f.dq hr).mul (g.dp hr)).sub ((f.dp hr).mul (g.dq hr))
    convert h using 1
    ring
  have hd : DifferentiableOn ℝ W (Ioi 0) :=
    fun r hr => (hw r hr).differentiableAt.differentiableWithinAt
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hd
    (fun x hx => (hw x hx).deriv) ht (show (0:ℝ) < 1 from zero_lt_one)

theorem mode_det (k : ℝ) (ht : 0 < t) :
    (mode k 1 0).q t * (mode k 0 1).p t - (mode k 1 0).p t * (mode k 0 1).q t = 1 := by
  simpa using (mode k 1 0).wronskian (mode k 0 1) ht

theorem Mode.transfer (f : Mode k) (ht : 0 < t) :
    f.q t = f.q 1 * (mode k 1 0).q t + f.p 1 * (mode k 0 1).q t ∧
    f.p t = f.q 1 * (mode k 1 0).p t + f.p 1 * (mode k 0 1).p t := by
  have hq := f.wronskian (mode k 0 1) ht
  have hp := (mode k 1 0).wronskian f ht
  simp only [mode_q_one, mode_p_one, mul_one, one_mul, zero_mul, mul_zero, sub_zero] at hq hp
  rw [← hq, ← hp]
  constructor
  · linear_combination -f.q t * mode_det k ht
  · linear_combination -f.p t * mode_det k ht

theorem Mode.unique (f g : Mode k) (hq : f.q 1 = g.q 1) (hp : f.p 1 = g.p 1)
    (ht : 0 < t) : f.q t = g.q t ∧ f.p t = g.p t := by
  rw [(f.transfer ht).1, (f.transfer ht).2, hq, hp]
  exact ⟨(g.transfer ht).1.symm,(g.transfer ht).2.symm⟩

/-- Data at any positive time determine the same positive-time orbit. -/
theorem Mode.unique_at (f g : Mode k) (hs : 0 < s) (hq : f.q s = g.q s)
    (hp : f.p s = g.p s) (ht : 0 < t) : f.q t = g.q t ∧ f.p t = g.p t := by
  have h (u : Mode k) : f.q 1 * u.p 1 - f.p 1 * u.q 1 = g.q 1 * u.p 1 - g.p 1 * u.q 1 := by
    rw [← f.wronskian u hs, ← g.wronskian u hs, hq, hp]
  exact f.unique g (by simpa using h (mode k 0 1)) (by simpa using h (mode k 1 0)) ht

theorem mode_at (k a b : ℝ) (hs : 0 < s) :
    ∃ f : Mode k, f.q s = a ∧ f.p s = b := by
  let f := mode k (a * (mode k 0 1).p s - b * (mode k 0 1).q s)
    (b * (mode k 1 0).q s - a * (mode k 1 0).p s)
  refine ⟨f, ?_⟩
  rw [(f.transfer hs).1, (f.transfer hs).2]
  simp only [f, mode_q_one, mode_p_one]
  constructor
  · linear_combination a * mode_det k hs
  · linear_combination b * mode_det k hs

#print axioms Mode.smooth
#print axioms Mode.wronskian
#print axioms mode_det
#print axioms Mode.transfer
#print axioms Mode.unique
#print axioms Mode.unique_at
#print axioms mode_at
end ADM.Gowdy
