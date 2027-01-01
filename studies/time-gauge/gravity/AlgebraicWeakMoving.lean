import AlgebraicWeakCertificate
import AlgebraicWeakCutoff

/-! # Uniform obstructions for cutoff-dependent pairings

No convergence of the cutoff pairings themselves is assumed.
-/
noncomputable section
namespace ADM.Quantum.Algebraic.Weak
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {σ : ℂ →+* ℂ}

def Test.error (t : Test) (F : Form σ) (z : ℂ) : ℝ :=
  ‖z - target F t.N t.M t.p t.p‖ + |z.re|

private theorem error_lower (t : Test) (F : Form σ) (z : ℂ) :
    |t.read F| ≤ t.error F z := by
  let w := target F t.N t.M t.p t.p
  calc
    |t.read F| = |(w-z).re + z.re| := by rw [Complex.sub_re,sub_add_cancel]; rfl
    _ ≤ |(w-z).re| + |z.re| := abs_add_le _ _
    _ ≤ ‖w-z‖ + |z.re| := add_le_add_right (Complex.abs_re_le_norm _) _
    _ = t.error F z := by rw [norm_sub_rev]; rfl

/-- Fix just the entry to protect. A finite collection of strictly
forward diagonal tests and a single positive constant work for every
pairing, every cutoff and every family of approximating numbers. -/
theorem uniform_obstruction (σ : ℂ →+* ℂ) (p q : Wave) :
    ∃ (s : Finset Test) (ε : ℝ), 0 < ε ∧
      ∀ (F : Form σ) (C : Test → ℂ), F p q ≠ 0 →
        ∃ t ∈ s, ε * ‖F p q‖ ≤ t.error F (C t) := by
  obtain ⟨s,a,h⟩ := certificate σ p q
  let r := ∑ t ∈ s, ‖a t‖
  have hr : 0 < 1 + r := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let ε := (1+r)⁻¹
  refine ⟨s,ε,inv_pos.mpr hr,fun F C hp => ?_⟩
  by_contra! hn
  have bound : ‖F p q‖ ≤ r * (ε * ‖F p q‖) := by
    calc
      ‖F p q‖ = ‖∑ t ∈ s, a t * (t.read F : ℂ)‖ := congrArg norm (h F)
      _ ≤ ∑ t ∈ s, ‖a t * (t.read F : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ s, ‖a t‖ * (ε * ‖F p q‖) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((error_lower t F _).trans (hn t ht).le) (norm_nonneg _)
      _ = r * (ε * ‖F p q‖) := (Finset.sum_mul _ _ _).symm
  have e : r * ε < 1 := by
    rw [show ε = (1+r)⁻¹ by rfl,← div_eq_mul_inv,div_lt_one hr]
    linarith
  rw [← mul_assoc] at bound
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hp) e).not_ge bound

variable {ι : Type*} {l : Filter ι}

/-- Vanishing real diagonal defects force every cutoff pairing entry
to vanish in the limit, without extracting a convergent subsequence. -/
theorem moving_zero (G : ι → Form σ)
    (h : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun i => (target (G i) N M p p).re) l (𝓝 0)) (p q : Wave) :
    Tendsto (fun i => G i p q) l (𝓝 0) := by
  obtain ⟨s,a,ha⟩ := certificate σ p q
  have ht (t : Test) : Tendsto (fun i => a t * (t.read (G i) : ℂ)) l (𝓝 0) := by
    have e := (Complex.continuous_ofReal.tendsto _).comp (h t.N t.M t.hn t.hm t.p)
    simpa only [Complex.ofReal_zero,mul_zero] using e.const_mul (a t)
  have e := tendsto_finset_sum (f := fun t i => a t * (t.read (G i) : ℂ))
    (a := fun _ => (0:ℂ)) s (fun t _ => ht t)
  simpa only [Finset.sum_const_zero,← ha] using e

/-- Scalar weak commutator tests with a moving right-hand pairing. -/
theorem moving_weak (G : ι → Form σ) (C : ι → R → R → Wave → ℂ)
    (hs : ∀ N M, Forward N → Forward M → ∀ p, Tendsto (fun i => (C i N M p).re) l (𝓝 0))
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun i => C i N M p - Complex.I * G i p (S N M p)) l (𝓝 0))
    (p q : Wave) : Tendsto (fun i => G i p q) l (𝓝 0) := by
  apply moving_zero G _ p q
  intro N M hn hm r
  have e := (hs N M hn hm r).sub
    ((Complex.continuous_re.tendsto _).comp (hc N M hn hm r))
  simpa only [Function.comp_def,Complex.sub_re,sub_sub_cancel,Complex.zero_re,sub_zero,
    target] using e

#print axioms uniform_obstruction
#print axioms moving_zero
#print axioms moving_weak
end ADM.Quantum.Algebraic.Weak
