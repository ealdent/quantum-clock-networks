import ModularTime.Snapshots
import ModularTime.Rank
import ModularTime.AnalyticTime

/-! Enough samples near just one date in the true model detect
every energy line. No bounds are placed on the rival dates. -/
namespace ModularTime.Dates
open Set Finset Real Filter Topology Unwrap
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*}
variable {E H : Sites d → ℝ} {R S : Sites d → Sites d → ℂ}
variable {T V : J → ℝ} {U : Sites d → Sites d → ℂ}

def clustered (T : J → ℝ) := ∃ t : ℝ, ∃ᶠ x in 𝓝[≠] t, x ∈ range T

theorem whole {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (h : clustered T) {f g : ℝ → B} (a : AnalyticOnNhd ℝ f univ)
    (b : AnalyticOnNhd ℝ g univ) (matchAll : ∀ i, f (T i) = g (T i)) :
    ∀ t, f t = g t := by
  obtain ⟨s,near⟩ := h
  have p : ∃ᶠ x in 𝓝[≠] s, f x = g x := by
    refine near.mono ?_
    rintro _ ⟨i,rfl⟩
    exact matchAll i
  exact fun t => a.eqOn_of_preconnected_of_frequently_eq b isPreconnected_univ
    (mem_univ _) p (mem_univ t)

theorem population_analytic (E : Sites d → ℝ) (R : Sites d → Sites d → ℂ)
    (u : Sites d → ℂ) : AnalyticOnNhd ℝ (population E R u) univ := by
  intro t _
  have h : AnalyticAt ℝ (sumDeriv E R u 0) t := by
    apply Finset.analyticAt_fun_sum (f := fun k s =>
      coefficient E R u s k * frequency E k ^ 0)
    intro k _
    have a : AnalyticAt ℝ (fun s : ℝ => Complex.exp (s * frequency E k)) t :=
      (analyticAt_cexp.restrictScalars).comp
        ((Complex.ofRealCLM.analyticAt _).mul (analyticAt_const (v := frequency E k)))
    exact (((analyticAt_const (v := conj (u k.1))).mul
      ((analyticAt_const (v := R k.1 k.2)).mul a)).mul
      (analyticAt_const (v := u k.2))).mul analyticAt_const
  exact (Complex.reCLM.analyticAt _).comp h

theorem clustered.lines (h : clustered T) (simple : Function.Injective E)
    (v : visible R) (r : hermitian R) : fixedLines E R T := by
  intro u
  constructor
  · rintro ⟨level,f⟩ q
    have e : ∀ x, population E R u x = level :=
      whole h (population_analytic E R u) (g := fun _ => level) (fun _ _ => analyticAt_const) f
    have all (m : ℕ) (x : ℝ) : (sumDeriv E R u m x).re = if m = 0 then level else 0 := by
      induction m generalizing x with
      | zero => exact e x
      | succ m ih =>
        have der : HasDerivAt (fun y => (sumDeriv E R u m y).re)
            (sumDeriv E R u (m+1) x).re x :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (sum_d E R u m x)
        simp_rw [ih] at der
        rw [if_neg (Nat.succ_ne_zero _)]
        exact der.unique (hasDerivAt_const _ _)
    exact nonflat E R simple v r u q 0 (fun m => (all (m+1) 0).trans (by simp))
  exact fun z => ⟨_,fun i => eigenline E R u z (T i)⟩

end
end ModularTime.Dates
