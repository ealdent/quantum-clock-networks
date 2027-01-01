import KernelTraceTorus

/-! # Positivity, Cauchy–Schwarz, and the mixed-derivative quadratic form -/
noncomputable section
namespace TorusSpace.KernelTrace
set_option maxHeartbeats 700000

theorem mean_nonneg (f : R) (h : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_cases e : f = 0
  · simp [e]
  obtain ⟨x,hx⟩ : ∃ x, eval x f ≠ 0 := by
    by_contra! he
    exact e (eval_ext fun y => by rw [he,map_zero])
  exact (avg_pos_of_point _ h x (lt_of_le_of_ne (h x) hx.symm)).le

theorem mean_mono {f g : R} (h : ∀ x, eval x f ≤ eval x g) : avg f ≤ avg g := by
  have h' := mean_nonneg (g-f) (fun x => by rw [map_sub]; exact sub_nonneg.mpr (h x))
  rwa [map_sub,sub_nonneg] at h'

theorem avg_sq_nonneg (f : R) : 0 ≤ avg (f^2) :=
  mean_nonneg _ (fun x => by rw [map_pow]; exact sq_nonneg _)

theorem cauchy (f g : R) : avg (f*g)^2 ≤ avg (f^2) * avg (g^2) := by
  by_cases hf : avg (f^2) = 0
  · rw [sq] at hf
    simp [avg_square f hf]
  have hp := lt_of_le_of_ne (avg_sq_nonneg f) (Ne.symm hf)
  let c := avg (f*g) / avg (f^2)
  have e : (g-c • f)^2 = g^2 - (2*c) • (f*g) + c^2 • (f^2) := by
    apply eval_ext
    intro x
    simp only [map_pow,map_sub,map_smul,map_add,map_mul,smul_eq_mul]
    ring
  have h := avg_sq_nonneg (g-c • f)
  rw [e,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  unfold c at h
  field_simp at h
  nlinarith

theorem mass_nonneg (f : R) : 0 ≤ mass f := by
  have h := point_bound f 0
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) traceConstant_pos

private theorem rotate_sq (a b : ℝ) (f g : R) :
    (a • f + (-b) • g)^2 + (b • f + a • g)^2 =
      (a^2+b^2) • (f^2 + g^2) := by
  apply eval_ext
  intro x
  simp only [map_pow,map_smul,map_add,smul_eq_mul]
  ring

private def total (l : List Word) (f : R) : ℝ :=
  (l.map fun w => avg ((Contact.partials w f)^2)).sum

private theorem total_rotate (l : List Word) (a b : ℝ) (f g : R) :
    total l (a • f + (-b) • g) + total l (b • f + a • g) =
      (a^2 + b^2) * (total l f + total l g) := by
  induction l with
  | nil => simp [total]
  | cons w l ih =>
    have e (h : R) : total (w::l) h = avg ((Contact.partials w h)^2) + total l h := by
      simp only [total,List.map_cons,List.sum_cons]
    rw [e,e,e,e,add_add_add_comm,ih,← map_add,map_add (Contact.partials w),
      map_add (Contact.partials w)]
    simp only [map_smul, rotate_sq, map_add, smul_eq_mul]
    ring

theorem mass_rotate (a b : ℝ) (f g : R) :
    mass (a • f + (-b) • g) + mass (b • f + a • g) =
      (a^2 + b^2) * (mass f + mass g) := total_rotate words a b f g

theorem mass_add_sub (f g : R) :
    mass (f+g) + mass (f-g) = 2*mass f + 2*mass g := by
  have h := mass_rotate 1 1 f g
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h
  linarith

#print axioms cauchy
#print axioms mass_rotate
#print axioms mass_add_sub
end TorusSpace.KernelTrace
