import OneTime
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/- **Whether there is a time.** Take universes without change that contain more and more clocks. Exactly one of two things is the case. Either the pairs of clocks keep a fixed amount of agreement, and then there are as many moments as one likes. Or they do not, and then nothing shows what the clocks show with a fixed strength. -/
namespace Whether
open scoped InnerProductSpace
open Accord Instants OneTime Filter

variable {V : ℕ → Type*} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℂ (V n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- **The criterion.** Something keeps showing what the clocks show if and only if the pairs of clocks keep agreeing. -/
theorem criterion (a : ∀ n, ι n → V n →L[ℂ] V n) (Ψ : ∀ n, V n) :
    (∃ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, ∃ x : V n, ‖x‖ ≤ 1 ∧ s ≤ ‖shown (a n) (Ψ n) x‖) ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ accord (a n) (Ψ n) := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s ^ 2, by positivity, h.mono ?_⟩
    rintro n ⟨x, hx, k⟩
    exact needed (a n) (Ψ n) hx hs.le k
  · rintro ⟨c, hc, h⟩
    refine ⟨√c, Real.sqrt_pos.mpr hc, h.mono fun n k => ?_⟩
    have p : 0 < √(accord (a n) (Ψ n)) := Real.sqrt_pos.mpr (hc.trans_le k)
    have m : ‖mean (a n) (Ψ n)‖ = √(accord (a n) (Ψ n)) := by rw [← mean_sq, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨(((√(accord (a n) (Ψ n)))⁻¹ : ℝ) : ℂ) • mean (a n) (Ψ n), ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), m, inv_mul_cancel₀ p.ne']
    · rw [shown_eq, inner_smul_left, ← shown_eq, reached, m, Complex.conj_ofReal, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), inv_mul_cancel_left₀ p.ne']
      exact Real.sqrt_le_sqrt k

/-- **Then there is a time, as fine as one likes.** If the pairs keep an agreement of at least `c`, then for every `K`, all universes with enough clocks are equal sums of `K` moments that can be told apart perfectly. The movement of the whole takes each moment to the next, and the clocks point at the moment with a length of at least `(1 - 1 / K) √(c / 2)`. -/
theorem time [∀ n, CompleteSpace (V n)] {go : ∀ n, ℝ → V n →ₗᵢ[ℂ] V n} {a : ∀ n, ι n → V n →L[ℂ] V n} {ω : ℕ → ℝ} {Ψ : ∀ n, V n} (h : ∀ n, Timeless (go n) (a n) (ω n) (Ψ n))
    (many : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop) {c : ℝ} (hc : 0 < c) (agree : ∀ᶠ n in atTop, c ≤ accord (a n) (Ψ n)) {K : ℕ} (hK : K ≠ 0) :
    ∀ᶠ n in atTop, Orthonormal ℂ (fun k : Fin K => moment (a n) (Ψ n) K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ n = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (a n) (Ψ n) K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go n t (moment (a n) (Ψ n) K θ) = p • moment (a n) (Ψ n) K (θ + ω n * t)) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(c / 2) ≤ s ∧ ∀ θ, ⟪moment (a n) (Ψ n) K θ, mean (a n) (moment (a n) (Ψ n) K θ)⟫_ℂ = s * turn θ := by
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  filter_upwards [agree, many.eventually_ge_atTop (2 * K / c), many.eventually_gt_atTop 0] with n h1 h2 h3
  have small : (K - 1 : ℝ) / Fintype.card (ι n) ≤ c / 2 := by
    rw [div_le_iff₀ hc] at h2
    rw [div_le_div_iff₀ h3 two_pos]
    linarith
  obtain ⟨e1, e2, e3, s, e4, e5⟩ := (h n).emerges hK (by linarith)
  refine ⟨e1, e2, e3, s, le_trans ?_ e4, e5⟩
  have : (0 : ℝ) ≤ 1 - 1 / K := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact k1
  gcongr
  linarith

#print axioms criterion
#print axioms time
end Whether

#print axioms Whether.criterion
#print axioms Whether.time
