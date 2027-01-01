import ClockFlow.Survival
import ClockFlow.OneSquare

/-! One-sided domination of survival probabilities implies full
commutation. The analytic lift of an endomorphism is only needed to
deduce this domination from one inclusion of real subspaces. -/
noncomputable section
namespace ClockFlow.Heat
variable {R E G : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Group G] {U V : ℝ → G} {A B : R}

variable {K J : Set ℂ} [CompactSpace K] [CompactSpace J]

theorem one_inequality (ρ : G →* R) (inj : Function.Injective ρ)
    (u : Spectrum K (A*A) (ρ ∘ U)) (v : Spectrum J (B*B) (ρ ∘ V))
    (act : R →* (E →L[ℝ] E)) (faithful : Function.Injective act) (j : E →L[ℝ] E)
    (p : Balance.Kernels (act A) (act B) j)
    (q : ∀ x, ‖act B (act A x)‖ ≤ ‖act A (act B x)‖) (s t : ℝ) :
    Commute (U s) (V t) := by
  have h : Balance.Test (act A) (act B) 0 := by
    intro x
    rw [zero_mul,add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (q x) _
  have m : Commute A B := by
    suffices A*B=B*A from this
    apply faithful
    rw [map_mul,map_mul]
    exact ContinuousLinearMap.ext ((Balance.exact p).mp h)
  have k := m.mul_left m
  have n := k.mul_right k
  have c := v.recover (u.recover n.symm s).symm t
  apply Commute.of_map inj
  exact c

/-- From the strip criterion of Longo–Witten, for every unitary
X preserving the real subspace, the strip lift of the product has a
contractive factor C at the midpoint. This interface only needs that
analytic data for the mismatch which actually occurs. -/
structure Lift (ρ : G →* R) (U V : ℝ → G) (X : ℝ → G) (A B C : R) (φ : R → ℂ) where
  F : ℂ → ℂ
  cont : Continuous F
  diff : DifferentiableOn ℂ F (Edge.band Real.pi)
  low : ∀ z : ℂ, z.im ≤ 0 →
    F z = φ (ρ (U (Real.exp z.re)*V (Real.exp (-z.re)))) -
      φ (ρ (V (Real.exp (-z.re))*U (Real.exp z.re)*X z.re))
  middle : F (↑(Real.pi/2)*Complex.I) = φ (A*B) - φ (B*A*C)

omit [NormedAlgebra ℂ R] in
theorem factor {ρ : G →* R} {C : R} {X : ℝ → G}
    (h : ∀ s, U (Real.exp s)*V (Real.exp (-s))=V (Real.exp (-s))*U (Real.exp s)*X s)
    (l : ∀ x y : R, x ≠ y → ∃ φ, φ x ≠ φ y ∧ Nonempty (Lift ρ U V X A B C φ)) :
    A*B=B*A*C := by
  by_contra p
  obtain ⟨φ,w,⟨r⟩⟩ := l _ _ p
  have a : Edge.Boundary 0 Real.pi r.F := by
    refine ⟨r.cont,r.diff,fun z _ t => ?_⟩
    rw [r.low z t,h,sub_self]
  have k : ↑(Real.pi/2)*Complex.I ∈ Edge.band Real.pi := by
    constructor <;> simp <;> linarith [Real.pi_pos]
  have e : r.F (↑(Real.pi/2)*Complex.I) = 0 := a.interior Real.pi_pos k
  rw [r.middle] at e
  exact w (sub_eq_zero.mp e)

end ClockFlow.Heat
