import ClockFlow.OneInequality

/-! Use a single inclusion, even at the level of real standard
subspaces. Explicit input: the analytic strip data for endomorphisms. -/
noncomputable section
namespace ClockFlow.Heat
variable {R E G : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Group G] {U V : ℝ → G} {A B : R}

variable [StarRing R] {K J : Set ℂ} [CompactSpace K] [CompactSpace J]
  {L : Type*} [PartialOrder L] [MulAction G L] {M : L} {D : ℝ → G}

def track (D : ℝ → G) (g : G) (s : ℝ) := D s * g * (D s)⁻¹

omit [PartialOrder L] in
theorem move_mismatch (d : Boost M U V D) (s : ℝ) :
    U (Real.exp s)*V (Real.exp (-s)) = V (Real.exp (-s))*U (Real.exp s)*
      track D (mismatch U V) s := by
  have w (X Y Z W : G) (p : D s*X=Z*D s) (q : D s*Y=W*D s) :
      D s*(X*Y)=Z*W*D s := by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]
  have m : U 1*V 1 = V 1*U 1*mismatch U V := (mul_inv_cancel_left _ _).symm
  apply mul_right_cancel (b := D s)
  rw [← w _ _ _ _ (d.pos s) (d.neg s),m,← mul_assoc,w _ _ _ _ (d.neg s) (d.pos s),
    track]
  simp only [mul_assoc,inv_mul_cancel,mul_one]

theorem one_inclusion (ρ : G →* R) (inj : Function.Injective ρ)
    (u : Spectrum K (A*A) (ρ ∘ U)) (v : Spectrum J (B*B) (ρ ∘ V))
    (act : R →* (E →L[ℝ] E)) (faithful : Function.Injective act) (j : E →L[ℝ] E)
    (p : Balance.Kernels (act A) (act B) j)
    (a : star A = A) (b : star B = B)
    (d : Boost M U V D) (mono : ∀ g : G, Monotone (fun Y : L => g • Y))
    (strip : ∀ g : G, g • M ≤ M → ∃ C : R,
      (∀ x, ‖act (star C) x‖ ≤ ‖x‖) ∧ ∀ x y : R, x ≠ y →
        ∃ φ, φ x ≠ φ y ∧ Nonempty (Lift ρ U V (track D g) A B C φ)) :
    U 1 • V 1 • M ≤ V 1 • U 1 • M ↔ ∀ s t, Commute (U s) (V t) := by
  constructor
  · intro h
    have g : mismatch U V • M ≤ M := by
      have k := mono (V 1*U 1)⁻¹ h
      dsimp only at k
      rw [← mul_smul (V 1),inv_smul_smul] at k
      rw [mismatch,mul_smul,mul_smul (U 1)]
      exact k
    obtain ⟨C,c,l⟩ := strip _ g
    have w := congrArg star (factor (move_mismatch d) l)
    rw [star_mul,star_mul,star_mul,a,b] at w
    apply one_inequality ρ inj u v act faithful j p
    intro x
    rw [← ContinuousLinearMap.mul_apply,← map_mul,w,map_mul,map_mul,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    apply c
  intro h
  rw [← mul_smul,← mul_smul,(h _ _).eq]

end ClockFlow.Heat
