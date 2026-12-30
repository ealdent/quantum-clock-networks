import ModularTime.SinglePair

namespace ModularTime.Choice
open Set Real Returns Ruler
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → ℝ} {Q : I → I → ℂ} {i j : I}

def sole (Q : I → I → ℂ) (i j : I) :=
  ∀ k l, k ≠ l → Q k l ≠ 0 → (i = k ∧ j = l) ∨ (i = l ∧ j = k)

theorem restrict (s : selectable E Q) (g : E i ≠ E j) (e : Q i j ≠ 0) :
    sole Q i j := fun _ _ m v => pair_only s g e m v

theorem agree (a : sole Q i j) (p r : I → ℝ)
    (e : phase (p i-p j) = phase (r i-r j)) : rename p Q = rename r Q := by
  funext k l
  by_cases w : k = l
  · simp [w,rename]
  by_cases u : Q k l = 0
  · simp [u,rename]
  rcases a k l w u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [rename,e]
  have q := congrArg (starRingEnd ℂ) e
  rw [← phase_neg,← phase_neg,neg_sub,neg_sub] at q
  simp only [rename,q]

theorem as_time (E : I → ℝ) (Q : I → I → ℂ) (t : ℝ) :
    shift E Q t = rename (fun i => E i*t) Q := by
  funext i j
  rw [shift,rename,sub_mul]

theorem sufficient (g : E i ≠ E j) (a : sole Q i j) (p : I → ℝ) :
    shift E Q ((p i-p j)/(E i-E j)) = rename p Q := by
  rw [as_time]
  apply agree a
  rw [← sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr g)]

/-- Classification for any number of joint eigenlines, with all
diagonal phase changes as symmetries of the supplied data. -/
theorem iff_one (g : E i ≠ E j) (e : Q i j ≠ 0) :
    selectable E Q ↔ sole Q i j :=
  ⟨fun s => restrict s g e,fun a => ⟨fun _ => Q,fun p => ⟨0,_,sufficient g a p⟩⟩⟩

theorem repeats (s : selectable E Q) (g : E i ≠ E j) (e : Q i j ≠ 0) :
    ∃ T : ℝ, T ≠ 0 ∧ ∀ t, shift E Q (t+T) = shift E Q t := by
  have b := sub_ne_zero.mpr g
  refine ⟨2*π/(E i-E j),div_ne_zero (by positivity) b,fun t => ?_⟩
  rw [as_time,as_time]
  apply agree (restrict s g e)
  rw [← sub_mul,← sub_mul,mul_add,mul_div_cancel₀ _ b,phase_add]
  simp [phase,Complex.exp_two_pi_mul_I]
end
end ModularTime.Choice
