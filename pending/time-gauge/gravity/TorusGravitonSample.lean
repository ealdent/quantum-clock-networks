import TorusGravitonSampleSeparation

/-! # A single-copy graviton clock on every bounded calibration window

The finite effect polynomials depend only on the calibrated operator and h.
The decoder also takes the window bound T. Neither uses the unknown time.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
variable {K : AntiWick.Infinite.End} {x : Hilbert} {n : ℕ} {T t ε y : ℝ}

variable {A : ℝ → End} {ψ : ℝ → ℝ → Hilbert} {N : ℝ → ℕ} {δ r : ℝ}

theorem complex_born (ha : IsSelfAdjoint K) (x : Hilbert) (n : ℕ) (k : Fin (n+1)) :
    ⟪x,measurement K n k x⟫_ℂ = (prob K n x k : ℂ) := by
  have h : conj ⟪x,measurement K n k x⟫_ℂ = ⟪x,measurement K n k x⟫_ℂ := by
    rw [inner_conj_symm]
    exact (effect_sa ha n k.val).isSymmetric _ _
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · exact (born K n x k).symm
  · rw [Complex.ofReal_im]
    linarith

theorem Prepared.calibration (p : Prepared T A ψ) {h : ℝ} (hh : 0 < h)
    (ht : |t| ≤ T) (hε : 0 < ε) :
    ε^2 * failure T (A h) (resolution h) (ψ h t) t ε ≤ Real.cosh T ^ 4 *
      (‖A h (ψ h t) - (signal t:ℂ) • ψ h t‖^2 + h) := by
  exact (failure_bound (p.selfadjoint h hh) (p.contraction h hh) (resolution_pos h)
    (p.unit h hh t ht) ht hε).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (resolution_cost hh)) (by positivity))

/-- Explicit physical measurement, calibration and discrimination guarantees.
The resolution counts outcomes minus one, with one copy per trial. -/
structure Reads (T : ℝ) (A : ℝ → End) (ψ : ℝ → ℝ → Hilbert) : Prop where
  valid : ∀ h > 0, IsPOVM (measurement (A h) (resolution h))
  born : ∀ h > 0, ∀ x : Hilbert, ∀ k,
    ⟪x,measurement (A h) (resolution h) k x⟫_ℂ = (prob (A h) (resolution h) x k : ℂ)
  normalized : ∀ h > 0, ∀ t : ℝ, |t| ≤ T →
    ∑ k, prob (A h) (resolution h) (ψ h t) k = 1
  in_window : ∀ h : ℝ, ∀ k, |reading T (resolution h) k| ≤ T
  tail : ∀ h > 0, ∀ t : ℝ, |t| ≤ T → ∀ ε > 0,
    ε^2 * failure T (A h) (resolution h) (ψ h t) t ε ≤ Real.cosh T ^ 4 *
      (‖A h (ψ h t) - (signal t:ℂ) • ψ h t‖^2 + h)
  mean_square : ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T →
    risk T (A h) (resolution h) (ψ h t) t < δ
  failure_uniform : ∀ ε > 0, TendstoUniformlyOn
    (fun h t => failure T (A h) (resolution h) (ψ h t) t ε)
    (fun _ => 0) (𝓝[>] (0:ℝ)) (Set.Icc (-T) T)
  separation : ∀ ε > 0, ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r t : ℝ,
    |r| ≤ T → |t| ≤ T → ε ≤ |t-r| → ‖⟪ψ h r,ψ h t⟫_ℂ‖ < δ
  orthogonal : ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → r ≠ t →
    Tendsto (fun h => ⟪ψ h r,ψ h t⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem Prepared.reads (p : Prepared T A ψ) (hT : 0 ≤ T) : Reads T A ψ where
  valid h hh := povm (p.selfadjoint h hh) (p.contraction h hh) _
  born h hh x k := complex_born (p.selfadjoint h hh) x _ k
  normalized h hh t ht := by rw [prob_sum,p.unit h hh t ht,one_pow]
  in_window h k := (decode_spec hT _).1
  tail _ hh _ ht _ hε := p.calibration hh ht hε
  mean_square _ hδ := p.risk_small resolution_limit hδ
  failure_uniform _ hε := p.failure_uniform resolution_limit hε
  separation _ hε _ hδ := p.separation hε hδ
  orthogonal _ _ hr ht hne := p.orthogonal hr ht hne

theorem clock {T : ℝ} (hT : 0 ≤ T) (K : ℝ → AntiWick.Infinite.End)
    (ψ : ℝ → ℝ → Hilbert) (ha : ∀ h > 0, IsSelfAdjoint (K h))
    (hc : ∀ h > 0, ‖K h‖ ≤ 1)
    (hu : ∀ h > 0, ∀ t : ℝ, |t| ≤ T → ‖ψ h t‖ = 1)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T →
      ‖K h (ψ h t) - ((-Real.tanh t : ℝ) : ℂ) • ψ h t‖ < ε) :
    Reads T K ψ :=
  Prepared.reads ⟨ha,hc,hu,hr⟩ hT

#print axioms complex_born
#print axioms Prepared.calibration
#print axioms clock

end Sample
end ADM.Quantum.Osgood.Pair
