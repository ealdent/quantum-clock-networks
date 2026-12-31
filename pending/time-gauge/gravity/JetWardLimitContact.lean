import JetWardLimitStage

/-! # Only disjoint matrix tests at depths two and three are needed -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1450000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

def Fades (v : ∀ n, E n) : Prop := Tendsto (fun n => ‖v n‖) atTop (𝓝 0)

theorem Fades.of_sq {v : ∀ n, E n} (h : Tendsto (fun n => ⟪v n,v n⟫_ℝ) atTop (𝓝 0)) :
    Fades v := by
  simpa only [Fades,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using h.sqrt

omit [∀ n, InnerProductSpace ℝ (E n)] in
theorem Fades.add {v w : ∀ n, E n} (hv : Fades v) (hw : Fades w) :
    Fades (fun n => v n + w n) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (by
    simpa only [add_zero] using (show Tendsto _ _ _ from hv).add (show Tendsto _ _ _ from hw))

omit [∀ n, InnerProductSpace ℝ (E n)] in
theorem Fades.sub {v w : ∀ n, E n} (hv : Fades v) (hw : Fades w) :
    Fades (fun n => v n - w n) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _) (by
    simpa only [add_zero] using (show Tendsto _ _ _ from hv).add (show Tendsto _ _ _ from hw))

/-- Distinct supports are required on the torus cover with a strict geometric gap.
The convergence tests only use real matrix elements on the indicated words. -/
def WeakAt (A : Scheme E) (k l : ℕ) : Prop :=
  ∀ f g : R, Disjoint (tsupport fun x => eval x f) (tsupport fun x => eval x g) →
    ∀ v w : List R, v.length = k → w.length = l →
      Tendsto (fun n => ⟪(A n).word v,(A n).bracket f g ((A n).word w)⟫_ℝ) atTop (𝓝 0)

def WeakLocal (A : Scheme E) : Prop := WeakAt A 2 0 ∧ WeakAt A 3 1 ∧ WeakAt A 4 0

def Separated (A : Scheme E) : Prop :=
  ∀ f g, Apart f g → Fades (fun n => (A n).bracket f g (A n).seed) ∧
    ∀ h, Fades (fun n => (A n).nest f g h)

private theorem inner_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Stage E) (f g : R) (y : E) :
    ⟪M.bracket f g M.seed,y⟫_ℝ = ⟪M.word [f,g],y⟫_ℝ - ⟪M.word [g,f],y⟫_ℝ := by
  rw [Stage.bracket_apply,inner_sub_left]
  rfl

private theorem inner_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Stage E) (f g h : R) (y : E) :
    ⟪M.nest f g h,y⟫_ℝ =
      (⟪M.word [f,g,h],y⟫_ℝ - ⟪M.word [g,f,h],y⟫_ℝ) -
      (⟪M.word [h,f,g],y⟫_ℝ - ⟪M.word [h,g,f],y⟫_ℝ) := by
  simp only [Stage.nest,Stage.bracket_apply,map_sub,inner_sub_left,Stage.word]

private theorem inner_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Stage E) (f g h : R) (y : E) :
    ⟪M.H h (M.nest f g h),y⟫_ℝ =
      (⟪M.word [h,f,g,h],y⟫_ℝ - ⟪M.word [h,g,f,h],y⟫_ℝ) -
      (⟪M.word [h,h,f,g],y⟫_ℝ - ⟪M.word [h,h,g,f],y⟫_ℝ) := by
  simp only [Stage.nest,Stage.bracket_apply,map_sub,inner_sub_left,Stage.word]

theorem WeakAt.binary (hA : WeakAt A 2 0) (f g : R) (ha : Apart f g) :
    Fades (fun n => (A n).bracket f g (A n).seed) := by
  have M := hA f g ha.disjoint
  apply Fades.of_sq
  simp_rw [inner_two _ f g]
  simpa only [Stage.word,sub_zero] using
    (M [f,g] [] rfl rfl).sub (M [g,f] [] rfl rfl)

theorem WeakAt.ternary (h₁ : WeakAt A 3 1) (h₀ : WeakAt A 4 0)
    (f g : R) (ha : Apart f g) (h : R) :
    Fades (fun n => (A n).nest f g h) := by
  have M := h₁ f g ha.disjoint
  have N := h₀ f g ha.disjoint
  apply Fades.of_sq
  have e (n : ℕ) :
      ⟪(A n).nest f g h,(A n).nest f g h⟫_ℝ =
      ⟪(A n).nest f g h,(A n).bracket f g ((A n).word [h])⟫_ℝ -
      ⟪(A n).H h ((A n).nest f g h),(A n).bracket f g ((A n).word [])⟫_ℝ := by
    rw [Stage.symm,← inner_sub_right]
    rfl
  simp_rw [e,inner_three,inner_four]
  simpa only [sub_zero] using
    (((M [f,g,h] [h] rfl rfl).sub (M [g,f,h] [h] rfl rfl)).sub
      ((M [h,f,g] [h] rfl rfl).sub (M [h,g,f] [h] rfl rfl))).sub
    (((N [h,f,g,h] [] rfl rfl).sub (N [h,g,f,h] [] rfl rfl)).sub
      ((N [h,h,f,g] [] rfl rfl).sub (N [h,h,g,f] [] rfl rfl)))

theorem WeakLocal.separated (hA : WeakLocal A) : Separated A := fun f g ha =>
  ⟨hA.1.binary f g ha,hA.2.1.ternary hA.2.2 f g ha⟩

#print axioms WeakAt.ternary
#print axioms WeakLocal.separated
end ADM.Quantum.JetWard.Regulated
