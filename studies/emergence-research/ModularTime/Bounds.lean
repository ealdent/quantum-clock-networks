import ModularTime.Curvature

/-! Compactness turns pointwise estimates into uniform constants.
We use these twice, for individual frequencies and for entire lists. -/
namespace ModularTime.Stability
open Set Filter Topology Metric
noncomputable section
variable {X F G : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Set X}

theorem glue (k : IsCompact K) (P : X → ℝ → Prop)
    (up : ∀ x ∈ K, ∀ a b : ℝ, 0 < a → a ≤ b → P x a → P x b)
    (localP : ∀ x ∈ K, ∃ a : ℝ, 0 < a ∧ ∀ᶠ y in 𝓝[K] x, P y a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, P x C := by
  refine k.induction_on (p := fun S => ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, x ∈ K → P x C) ?_ ?_ ?_ ?_ |>.imp
    (fun _ h => ⟨h.1,fun x hx => h.2 x hx hx⟩)
  · exact ⟨1,one_pos,by simp⟩
  · intro s t st
    rintro ⟨C,c,q⟩
    exact ⟨C,c,fun x a => q x (st a)⟩
  · intro s t
    rintro ⟨C,c,q⟩ ⟨D,d,r⟩
    refine ⟨max C D,lt_of_lt_of_le c (le_max_left _ _),?_⟩
    rintro x (a|a) hx
    · exact up x hx C _ c (le_max_left _ _) (q x a hx)
    exact up x hx D _ d (le_max_right _ _) (r x a hx)
  intro x hx
  obtain ⟨a,p,t⟩ := localP x hx
  exact ⟨{y | P y a}, t, a,p,fun _ hy _ => hy⟩

theorem ratio {p q : X → ℝ} (k : IsCompact K) (a : Continuous p) (b : Continuous q)
    (n : ∀ x ∈ K, 0 ≤ q x) (v : ∀ x ∈ K, q x = 0 → p x < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, p x < C*q x := by
  refine glue k (fun x C => p x < C*q x)
    (fun x hx _ _ _ le h => lt_of_lt_of_le h (mul_le_mul_of_nonneg_right le (n x hx))) ?_
  intro x hx
  obtain ⟨C,c,r⟩ : ∃ C : ℝ, 0 < C ∧ p x < C*q x := by
    rcases (n x hx).eq_or_lt with z|z
    · exact ⟨1,one_pos,by rw [← z,mul_zero]; exact v x hx z.symm⟩
    obtain ⟨C,h⟩ := exists_gt (max 0 (p x / q x))
    exact ⟨C,(max_lt_iff.mp h).1,(div_lt_iff₀ z).mp (max_lt_iff.mp h).2⟩
  exact ⟨C,c,(a.continuousWithinAt.eventually_lt
    (continuous_const.mul b).continuousWithinAt r)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Set E} {f : E → F} {g : E → G}

theorem compare (k : IsCompact L) (a : ContDiff ℝ 2 f) (b : Differentiable ℝ g)
    (v : ∀ x ∈ L, g x = 0 → f x = 0 ∧ HasFDerivAt f (0 : E →L[ℝ] F) x ∧
      Function.Injective (fderiv ℝ g x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ L, ‖f x‖ ≤ C*‖g x‖^2 := by
  refine glue k (fun x C => ‖f x‖ ≤ C*‖g x‖^2)
    (fun _ _ _ _ _ le h => h.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))) ?_
  intro x hx
  by_cases z : g x = 0
  · obtain ⟨h,j,r⟩ := v x hx z
    obtain ⟨C,c,e⟩ := local_test a h j z (b x).hasFDerivAt r
    exact ⟨C,c,e.filter_mono nhdsWithin_le_nhds⟩
  let C := (‖f x‖+1)/‖g x‖^2
  have p := norm_pos_iff.mpr z
  have e : ‖f x‖ < C*‖g x‖^2 := by
    unfold C
    rw [div_mul_cancel₀ _ (by positivity : ‖g x‖^2 ≠ 0)]
    linarith
  have c : Continuous (fun y => C*‖g y‖^2) := continuous_const.mul (b.continuous.norm.pow 2)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [a.continuous.norm.continuousWithinAt.eventually_lt c.continuousWithinAt e] with _ h
  exact h.le

end
end ModularTime.Stability
