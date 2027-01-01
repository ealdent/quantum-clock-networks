import AlgebraicWeakDiagonal

/-! # Failure of weak closure on the full ADM polynomial space

The approximants may be arbitrary complex numbers, indexed by any
nontrivial filter. They need no linearity in the lapse or the waves.
-/
noncomputable section
namespace ADM.Quantum.Algebraic.Weak
open TorusSpace Wheeler Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {σ : ℂ →+* ℂ} (F : Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ)
  {ι : Type*} {l : Filter ι}

/-- It suffices to test convergence of the real part on the diagonal.
The one-sided error condition need only recur arbitrarily far along
the filter, separately for each test. -/
theorem recurrent_zero (c : ι → R → R → Wave → ℝ)
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => c a N M p) l (𝓝 (target F N M p p).re))
    (hs : ∀ N M, Forward N → Forward M → ∀ p, ∀ ε > 0,
      ∃ᶠ a in l, c a N M p ≤ ε) : F = 0 := by
  apply dissipative_zero F
  intro N M hn hm p
  by_contra! h
  have e := (hc N M hn hm p).eventually (lt_mem_nhds (half_lt_self h))
  obtain ⟨a,ha,hb⟩ := ((hs N M hn hm p _ (half_pos h)).and_eventually e).exists
  exact hb.not_ge ha

variable [l.NeBot]

theorem diagonal_zero (c : ι → R → R → Wave → ℂ)
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => (c a N M p).re) l (𝓝 (target F N M p p).re))
    (hs : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => (c a N M p).re) l (𝓝 0)) : F = 0 :=
  dissipative_zero F fun N M hn hm p =>
    (tendsto_nhds_unique (hc N M hn hm p) (hs N M hn hm p)).le

/-- Matrix elements may have a skew defect tending to zero. Only the
diagonal part and the strictly positive lapses are needed. -/
theorem asymptotic_zero (C : ι → R → R → Wave → Wave → ℂ)
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => C a N M p p) l (𝓝 (target F N M p p)))
    (hs : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => C a N M p p + conj (C a N M p p)) l (𝓝 0)) : F = 0 := by
  apply dissipative_zero F
  intro N M hn hm p
  have h := hc N M hn hm p
  have e := tendsto_nhds_unique (h.add ((Complex.continuous_conj.tendsto _).comp h)) (hs N M hn hm p)
  have b := congrArg Complex.re e
  rw [Complex.add_re,Complex.conj_re,Complex.zero_re] at b
  linarith only [b]

theorem weak_zero (C : ι → R → R → Wave → Wave → ℂ)
    (hc : ∀ N M p q,
      Tendsto (fun a => C a N M p q) l (𝓝 (Complex.I * F p (S N M q))))
    (hs : ∀ a N M p q, C a N M p q = -conj (C a N M q p)) : F = 0 := by
  apply asymptotic_zero F C (l := l) (fun N M _ _ p => hc N M p p)
  intro N M _ _ p
  rw [show (fun a => C a N M p p + conj (C a N M p p)) = (fun _ => 0)
    from funext fun a => add_eq_zero_iff_eq_neg.mpr (hs a N M p p)]
  exact tendsto_const_nhds

#print axioms recurrent_zero
#print axioms diagonal_zero
#print axioms asymptotic_zero
#print axioms weak_zero
end ADM.Quantum.Algebraic.Weak
