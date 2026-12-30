import ModularTime.EndGrid

noncomputable section
namespace ModularTime.Endpoints
open Real MeasureTheory Filter

def agrees (μ : Measure ℝ) (w : ℝ) (n : ℤ) (t : ℝ) :=
  deficit μ t=w*loss t n

theorem four {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℤ}
    (a : agrees μ 1 n (π/√17)) (b : agrees μ 1 n (2*(π/√17)))
    (c : agrees μ 1 n (π/√19)) (d : agrees μ 1 n (2*(π/√19))) :
    ∀ᵐ x ∂μ, x=(n:ℝ) ∨ x= -(n:ℝ) := by
  simp only [agrees,one_mul] at a b c d
  filter_upwards [two_cos a b,two_cos c d] with x u v
  exact or_self_iff.mp (no_alias u v)

theorem shift_alias {x d : ℝ} {n : ℤ}
    (a : cos (d*x)=1 ∨ cos (d*x)=cos (d*n)) :
    ∃ m : ℤ, (m=0 ∨ m=n) ∧ cos (d*x)=cos (d*m) := by
  rcases a with h|h
  · exact ⟨0,Or.inl rfl,by simpa using h⟩
  · exact ⟨n,Or.inr rfl,h⟩

theorem six {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℤ} {w : ℝ}
    (a : agrees μ w n (π/√17)) (b : agrees μ w n (2*(π/√17)))
    (c : agrees μ w n (3*(π/√17))) (d : agrees μ w n (π/√19))
    (e : agrees μ w n (2*(π/√19))) (f : agrees μ w n (3*(π/√19))) :
    ∀ᵐ x ∂μ, x=0 ∨ x=(n:ℝ) ∨ x= -(n:ℝ) := by
  unfold agrees at *
  filter_upwards [three_cos a b c,three_cos d e f] with x u v
  obtain ⟨k,q,i⟩ := shift_alias u
  obtain ⟨l,r,j⟩ := shift_alias v
  have step {m : ℤ} (s : m=0 ∨ m=n) (t : x=m ∨ x= -(m:ℝ)) :
      x=0 ∨ x=(n:ℝ) ∨ x= -(n:ℝ) := by
    rcases s with h|h
    · exact Or.inl (by simpa [h] using t)
    · exact Or.inr (by simpa only [h] using t)
  exact (no_alias i j).elim (step q) (step r)

/-- The only use of the zero-line assumption in this filter. -/
theorem mass {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℤ} {w t : ℝ}
    (h : ∀ᵐ x ∂μ, x=0 ∨ x=(n:ℝ) ∨ x= -(n:ℝ)) (z : ∀ᵐ x ∂μ, x≠0)
    (a : agrees μ w n t) (p : loss t n≠0) : μ.real Set.univ=w := by
  have q : deficit μ t=∫ _ : ℝ, loss t n ∂μ := by
    apply integral_congr_ae
    filter_upwards [h,z] with x hx nz
    rcases hx.resolve_left nz with u|u <;> simp [u,loss]
  rw [integral_const,smul_eq_mul] at q
  exact mul_right_cancel₀ p (q.symm.trans a)

end ModularTime.Endpoints

