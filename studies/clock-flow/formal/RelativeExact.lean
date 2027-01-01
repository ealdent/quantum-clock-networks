import ClockFlow.RelativeGauge

/-! An embedding faithful to all charge-preserving observables
must cover every label. Classify it at minimum dimension. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

variable {T : Matrix (L × I) I ℂ}

theorem enough (h : preserves e T) : covers T := by
  intro i
  by_contra! z
  have s : Across e e (Matrix.single i i 1 : Obs I) := by
    intro j k v
    by_cases p : i=j
    · by_cases q : i=k
      · rw [← p,← q]
      simp [q] at v
    simp [p] at v
  have a := congrArg (fun M : Obs I => M i i) (h _ s)
  have b (x : L × I) : (here L (Matrix.single i i 1) * T) x i = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    rintro ⟨l,j⟩ _
    by_cases k : i=j
    · subst j
      rw [z,mul_zero]
    simp [here,k]
  have g : pull T (here L (Matrix.single i i 1)) i i = 0 := by
    rw [pull,Matrix.mul_assoc,Matrix.mul_apply]
    simp [b]
  exact one_ne_zero ((Matrix.single_apply_same _ _ _).symm.trans (a.symm.trans g))

theorem exact_form (z : energy (matchCharge e f) * T = 0)
    (h : Tᴴ*T=1) (p : preserves e T)
    (n : Fintype.card (Set.range e) = Fintype.card L) :
    ∃ (c : I → L) (d : I → ℂ), (∀ i, e i=f (c i)) ∧ blockPhase e d ∧
      T = pair c * diagonal d := by
  obtain ⟨c,m,U,⟨r,g⟩,_⟩ := smallest z h (enough p) n
  rw [g] at p
  obtain ⟨d,b,a⟩ := (central_form r).mp ((gauge m (full_levels m n) r).mp p)
  exact ⟨c,d,m,b,by rw [g,a]⟩

theorem keep_phase (m : ∀ i, e i=f (c i)) (a : Function.Injective f)
    {d : I → ℂ} (b : blockPhase e d) :
    let S := pair c * diagonal d
    Sᴴ*S=1 ∧ energy (matchCharge e f)*S=0 ∧ preserves e S := by
  have r : Reversible (diagonal d) := by
    have u : (diagonal d)ᴴ * diagonal d = 1 := by
      ext i j : 1
      by_cases k : i=j
      · subst j
        simpa [mul_diagonal] using b.1 i
      simp [mul_diagonal,k]
    exact ⟨u,Matrix.mul_eq_one_comm.mp u⟩
  refine ⟨?_,?_,(gauge m a r).mpr ((central_form r).mpr ⟨d,b,rfl⟩)⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pair c)ᴴ,pair_iso,
      Matrix.one_mul,r.1]
  rw [← Matrix.mul_assoc,fixed_charge m,Matrix.zero_mul]

end ClockFlow.RelativeCode
