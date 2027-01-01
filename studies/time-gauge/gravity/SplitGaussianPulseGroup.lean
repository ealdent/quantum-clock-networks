import SplitGaussianPulseWeak

/-! # Universal microscopic matrix elements and transition probabilities -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}


variable {p q : ℕ → H} {x y v : H}

theorem Generates.gaussian_moving (hu : Generates J A e U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (hτ : Tendsto τ atTop (𝓝 t))
    (hx : Tendsto p atTop (𝓝 x)) (hy : Tendsto q atTop (𝓝 y)) :
    Tendsto (fun j => phase (e j) (τ j/s j) * ⟪p j,U j (τ j/s j) (q j)⟫_ℂ) atTop
      (𝓝 ((Real.exp (-V*t^2/2):ℂ) * ⟪x,y⟫_ℂ)) := by
  obtain ⟨C,hC⟩ := hy.norm.bddAbove_range
  refine (hu.pulse q).gaussian hJ ha hs h hτ (C:=C) ?_ ?_ hx
  · intro j r
    rw [unitary_norm (hu.law j)]
    exact hC ⟨j,rfl⟩
  · refine hy.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [(hu.law j).zero,ContinuousLinearMap.one_apply]

theorem Generates.gaussian (hu : Generates J A e U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (hτ : Tendsto τ atTop (𝓝 t))
    (x y : H) :
    Tendsto (fun j => phase (e j) (τ j/s j) * ⟪x,U j (τ j/s j) y⟫_ℂ) atTop
      (𝓝 ((Real.exp (-V*t^2/2):ℂ) * ⟪x,y⟫_ℂ)) :=
  hu.gaussian_moving hJ ha hs h hτ tendsto_const_nhds tendsto_const_nhds

theorem Generates.gaussian_unshifted (hu : Generates J A (fun _ => 0) U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (hτ : Tendsto τ atTop (𝓝 t))
    (x y : H) :
    Tendsto (fun j => ⟪x,U j (τ j/s j) y⟫_ℂ) atTop
      (𝓝 ((Real.exp (-V*t^2/2):ℂ) * ⟪x,y⟫_ℂ)) := by
  simpa [phase] using hu.gaussian hJ ha hs h hτ x y

theorem Generates.gaussian_transition (hu : Generates J A e U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (hτ : Tendsto τ atTop (𝓝 t))
    (hx : Tendsto p atTop (𝓝 x)) (hy : Tendsto q atTop (𝓝 y)) :
    Tendsto (fun j => ‖⟪p j,U j (τ j/s j) (q j)⟫_ℂ‖^2) atTop
      (𝓝 (Real.exp (-V*t^2) * ‖⟪x,y⟫_ℂ‖^2)) := by
  have hh := (hu.gaussian_moving hJ ha hs h hτ hx hy).norm.pow 2
  simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_pow] at hh
  rwa [sq (Real.exp _),←Real.exp_add,show -V*t^2/2 + -V*t^2/2 = -V*t^2 by ring] at hh

theorem Generates.gaussian_survival (hu : Generates J A e U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (hτ : Tendsto τ atTop (𝓝 t))
    (hv : ‖v‖ = 1) :
    Tendsto (fun j => ‖⟪v,U j (τ j/s j) v⟫_ℂ‖^2) atTop (𝓝 (Real.exp (-V*t^2))) := by
  simpa [inner_self_eq_norm_sq_to_K,hv] using hu.gaussian_transition hJ ha hs h hτ
    (tendsto_const_nhds (x:=v)) (tendsto_const_nhds (x:=v))

#print axioms Generates.gaussian_moving
#print axioms Generates.gaussian
#print axioms Generates.gaussian_unshifted
#print axioms Generates.gaussian_transition
#print axioms Generates.gaussian_survival
end ADM.SplitWick.Recovery
