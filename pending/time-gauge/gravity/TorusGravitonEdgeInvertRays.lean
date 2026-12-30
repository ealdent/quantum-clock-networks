import TorusGravitonEdgeFlowBase

/-! # Three projective readings determine the real transfer up to sign -/

namespace ADM.Quantum.Osgood.Pair.Edge

/-- The two coordinate rays and their sum, measured at one frequency. -/
def SamePhase (k x t l y u : ℝ) : Prop :=
  phase k x t 1 0 = phase l y u 1 0 ∧
  phase k x t 0 1 = phase l y u 0 1 ∧
  phase k x t 1 1 = phase l y u 1 1

/-- The two coordinate rays make the relative transfer diagonal. The third
ray equates its diagonal entries, and the determinant fixes their modulus. -/
private theorem three_rays {a b c d A B C D : ℝ}
    (hx : a * d - b * c = 1) (hy : A * D - B * C = 1)
    (h₁ : a * C = c * A) (h₂ : b * D = d * B)
    (h₃ : (a + b) * (C + D) = (c + d) * (A + B)) :
    ∃ s : ℝ, |s| = 1 ∧ a = s * A ∧ b = s * B ∧ c = s * C ∧ d = s * D := by
  let s := a * D - c * B
  have hs : s = d * A - b * C := by
    unfold s
    linear_combination h₃ - h₁ - h₂
  have ha : a = s * A := by
    unfold s
    linear_combination -a * hy - B * h₁
  have hc : c = s * C := by
    unfold s
    linear_combination -c * hy - D * h₁
  have hb : b = s * B := by
    rw [hs]
    linear_combination -b * hy + A * h₂
  have hd : d = s * D := by
    rw [hs]
    linear_combination -d * hy + C * h₂
  have hsq : s * s = 1 := by
    calc
      s * s = s * s * (A * D - B * C) := by rw [hy, mul_one]
      _ = a * d - b * c := by rw [ha, hb, hc, hd]; ring
      _ = 1 := hx
  refine ⟨s, ?_, ha, hb, hc, hd⟩
  rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]

variable {k x t l y u : ℝ}

theorem SamePhase.transfer_sign (h : SamePhase k x t l y u) (hk : k ≠ 0) (hl : l ≠ 0) :
    ∃ s : ℝ, |s| = 1 ∧
      aa k x t = s * aa l y u ∧ bb k x t = s * bb l y u ∧
      cc k x t = s * cc l y u ∧ dd k x t = s * dd l y u := by
  have cross {q p : ℝ} (hp : q ≠ 0 ∨ p ≠ 0) (he : phase k x t q p = phase l y u q p) :=
    (ray_eq_iff (transfer_ne hk x t hp) (transfer_ne hl y u hp)).mp he
  apply three_rays (det hk x t) (det hl y u)
  · simpa using cross (.inl one_ne_zero) h.1
  · simpa using cross (.inr one_ne_zero) h.2.1
  · simpa using cross (.inl one_ne_zero) h.2.2

#print axioms SamePhase.transfer_sign

end ADM.Quantum.Osgood.Pair.Edge
