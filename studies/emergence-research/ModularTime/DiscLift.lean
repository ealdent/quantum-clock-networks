import ModularTime.DiscLog

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

variable {f : ℂ → ℂ}

/-- A nonvanishing continuous function on the disc has a continuous logarithm. -/
theorem logarithm (c : ContinuousOn f disc) (h : ∀ z ∈ disc, f z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L disc ∧ ∀ z ∈ disc, Complex.exp (L z) = f z := by
  obtain ⟨n,k,q⟩ := fine c h
  have m : ∀ j ≤ n, ∃ L : ℂ → ℂ, ContinuousOn L disc ∧
      ∀ z ∈ disc, Complex.exp (L z) = f (radial n j z) := by
    intro j w
    induction j with
    | zero =>
      exact ⟨fun _ => Complex.log (f 0), continuousOn_const,
        fun z _ => by simp [radial,Complex.exp_log (h _ center_mem)]⟩
    | succ j ih =>
      have v : j ≤ n := by omega
      obtain ⟨L,a,r⟩ := ih v
      refine ⟨fun z => L z + Complex.log (f (radial n (j+1) z)/f (radial n j z)),
        a.add (ContinuousOn.clog ?_ (q j w)),?_⟩
      · have cont (i : ℕ) : ContinuousOn (radial n i) disc := by unfold radial;fun_prop
        exact (c.comp (cont _) (segment w k)).div (c.comp (cont _) (segment v k))
          (fun z t => h _ (segment v k t))
      intro z t
      rw [Complex.exp_add,r z t,Complex.exp_log (div_ne_zero (h _ (segment w k t))
        (h _ (segment v k t))),mul_div_cancel₀ _ (h _ (segment v k t))]
  obtain ⟨L,a,r⟩ := m n le_rfl
  refine ⟨L,a,fun z t => ?_⟩
  simpa [radial,div_self (show (n:ℝ) ≠ 0 by positivity)] using r z t

end ModularTime.Comparison.Noise
end
