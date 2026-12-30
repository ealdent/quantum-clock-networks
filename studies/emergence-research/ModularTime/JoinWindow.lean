import ModularTime.MomentTest

/-! Join the compact Taylor estimate with a tail bound derived from
the near-returns of a given list of dates. -/
namespace ModularTime.Moments
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {d : E} {G : F} {C ε M b θ : ℝ} {w : ℝ → ℝ}
  {A Q : F →L[ℝ] ℝ} {R : F →L[ℝ] E}
variable {U : E × ℝ → F} {t : E} {W : Set E} {usable : ℝ → ℝ → Prop}

def controlled (U : E × ℝ → F) (t : E) (w : ℝ → ℝ) (usable : ℝ → ℝ → Prop)
    (Q : F →L[ℝ] ℝ) (R : F →L[ℝ] E) :=
  ∃ U₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ s, ∀ b θ : ℝ,
    0 < b → b ≤ 1 → 0 ≤ θ → usable b θ → ∀ x, U₀ ≤ |x| →
    ‖R (U (s,x))‖ ≤ D*(Q (U (s,x))/b)+ε*w x*(‖s-t‖+b*θ)

omit [CompleteSpace F] in
theorem join (size : ∀ z, ‖U z‖ ≤ 1) (n : ∀ z, 0 ≤ Q (U z)) (cost : ∀ x, |x| ≤ w x)
    (outer : controlled U t w usable Q R)
    (inner : ∀ K : Set ℝ, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ s ∈ W, ∀ x ∈ K,
      ‖R (U (s,x))-A (U (s,x)) • (s-t)‖ ≤ C*(‖s-t‖^2 + Q (U (s,x)))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s ∈ W, ∀ b θ : ℝ,
      0 < b → b ≤ 1 → 0 ≤ θ → usable b θ →
      ∀ x, test R A Q (s-t) C ε b θ w (fun y => U (s,y)) x := by
  intro ε e
  obtain ⟨U₀,l⟩ := outer
  obtain ⟨D,d,h⟩ := l (ε/2) (by positivity)
  let L := max U₀ (‖A‖/(ε/2))
  obtain ⟨C,c,k⟩ := inner (Icc (-L) L) isCompact_Icc
  refine ⟨C+D,by positivity,fun s hs b θ bp bu tp g x => ?_⟩
  have w0 := (abs_nonneg _).trans (cost x)
  have z := n (s,x)
  unfold test
  rcases le_total |x| L with u|u
  · refine (k s hs x (abs_le.mp u)).trans ((mul_le_mul
      (le_add_of_nonneg_right d.le) (add_le_add le_rfl (le_div_self z bp bu))
      (by positivity) (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨v,a⟩ := max_le_iff.mp u
  have p := (div_le_iff₀' (by positivity : 0 < ε/2)).mp (a.trans (cost x))
  have m := ((A.le_opNorm (U (s,x))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (size _))).trans p
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  refine (add_le_add (h s b θ bp bu tp g x v)
    (mul_le_mul m (le_add_of_nonneg_right (by positivity : 0 ≤ b*θ)) (norm_nonneg _)
      (by positivity))).trans ?_
  nlinarith [show 0 ≤ C*(Q (U (s,x))/b) by positivity,
    show 0 ≤ (C+D)*‖s-t‖^2 by positivity]

end
end ModularTime.Moments
