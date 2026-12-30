import ModularTime.DriftBase

noncomputable section
namespace ModularTime.Drift
variable {A : Type*} [NormedRing A] [NormedSpace ℝ A]
variable {C T : ℝ → A} {h q e : ℝ}
namespace Step
variable (B : Step C T h q e)
include B

omit [NormedSpace ℝ A] in
theorem add {s t : ℝ} (a : 0 ≤ s) (b : 0 ≤ t) (u : t ≤ h) :
    ‖C (s+t)-T (s+t)‖ ≤ (1+s/h)*q + (‖C s-T s‖+‖C t-T t‖) := by
  rw [B.group,← sub_add_sub_cancel (C (s+t)) (C s*C t)]
  exact norm_add_le_of_le (B.product s t a b u) (mul_error (B.contract s) (B.bounded t))

omit [NormedSpace ℝ A] in
theorem middle {M t : ℝ} (m : ∀ x, 0 ≤ x → x ≤ h → ‖C x-T x‖ ≤ M)
    (a : 0 ≤ t) (b : t ≤ h) : ‖C (t+t)-T (t+t)‖ ≤ M+2*q+e := by
  rcases le_total (t+t) h with w|w
  · linarith [m (t+t) (by linarith) w, B.defect, B.precision]
  · have z : 0 ≤ t+t-h := by linarith
    have j : t+t-h ≤ h := by linarith
    have u := B.add z B.time.le le_rfl
    rw [sub_add_cancel] at u
    have k := (div_le_one B.time).mpr j
    nlinarith [m _ z j, B.measured,B.defect]

theorem halve {M t : ℝ} (m : ∀ x, 0 ≤ x → x ≤ h → ‖C x-T x‖ ≤ M)
    (a : 0 ≤ t) (b : t ≤ h) : 3/2 * ‖C t-T t‖ ≤ M+4*q+e := by
  have z := near_square (B.small _ a b)
  rw [← B.group] at z
  have u := B.middle m a b
  have l := B.product _ _ a a b
  rw [norm_sub_rev] at l
  have k := norm_add_le_of_le l u
  rw [sub_add_sub_cancel] at k
  nlinarith [(div_le_one B.time).mpr b,B.defect]

/-- Doubling modulo one measured step improves the error from amplitude
scale to probability scale on the entire first interval. -/
theorem interval {s : ℝ} (a : 0 ≤ s) (b : s ≤ h) :
    ‖C s-T s‖ ≤ 8*q+2*e := by
  let S := (fun x => ‖C x-T x‖) '' Set.Icc 0 h
  have ne : S.Nonempty := ⟨_,s,⟨a,b⟩,rfl⟩
  have ub : BddAbove S := by
    use 2
    rintro _ ⟨x,_,rfl⟩
    exact (norm_sub_le_of_le (B.contract x) (B.bounded x)).trans (by norm_num)
  have m : ∀ x, 0 ≤ x → x ≤ h → ‖C x-T x‖ ≤ sSup S :=
    fun x l r => le_csSup ub ⟨x,⟨l,r⟩,rfl⟩
  have z : sSup S ≤ (sSup S+4*q+e)*(2/3) := by
    apply csSup_le ne
    rintro _ ⟨x,⟨l,r⟩,rfl⟩
    change ‖C x-T x‖ ≤ _
    linarith [B.halve m l r]
  linarith [m _ a b]

end Step

end ModularTime.Drift
