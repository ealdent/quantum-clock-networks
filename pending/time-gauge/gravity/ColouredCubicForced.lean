import ColouredCubicInverse

/-! # Time-dependent test of the free cubic correction

Only the scalar equations on the momentum-conserving three-particle
probes are imposed. No domain for a vector-valued Hamiltonian or
derivative is assumed. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

open MeasureTheory

/-- The i is placed inside the derivative. The source has an arbitrary
scalar switching function and fixed momentum dependence. -/
def Forced (m a b s : ℝ) (g : ℝ → ℂ) (ψ : ℝ → Space) (t : ℝ) : Prop :=
  ∀ p : Pair, HasDerivAt (fun r : ℝ => Complex.I * ⟪ket p,ψ r⟫_ℂ)
    ((energy m p:ℂ) * ⟪ket p,ψ t⟫_ℂ + 6 * profile m a b s (g t) p) t

theorem integrated {m a b s u v : ℝ} {g : ℝ → ℂ} {ψ : ℝ → Space}
    (hg : IntervalIntegrable g volume u v) (hψ : IntervalIntegrable ψ volume u v)
    (he : ∀ t ∈ Set.uIcc u v, Forced m a b s g ψ t) (p : Pair) :
    ⟪ket p,Complex.I • (ψ v - ψ u)⟫_ℂ =
      (energy m p:ℂ) * ⟪ket p,∫ t in u..v, ψ t⟫_ℂ +
        6 * profile m a b s (∫ t in u..v, g t) p := by
  have hi : IntervalIntegrable (fun t => ⟪ket p, ψ t⟫_ℂ) volume u v :=
    ⟨(innerSL ℂ (ket p)).integrable_comp hψ.1,(innerSL ℂ (ket p)).integrable_comp hψ.2⟩
  have hc := hi.const_mul (energy m p:ℂ)
  have hd := (hg.mul_const (amplitude m a b s p:ℂ)).const_mul 6
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun r => Complex.I * ⟪ket p,ψ r⟫_ℂ) (fun t ht => he t ht p) (hc.add hd)
  have q := (innerSL ℂ (ket p)).intervalIntegral_comp_comm hψ
  simp only [innerSL_apply] at q
  unfold profile at e
  rw [intervalIntegral.integral_add hc hd,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,q] at e
  rw [inner_smul_right,inner_sub_right,mul_sub,profile]
  exact e.symm

theorem integrated_test {m a b s u v : ℝ} {g : ℝ → ℂ} {ψ : ℝ → Space}
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : IntervalIntegrable g volume u v) (hψ : IntervalIntegrable ψ volume u v)
    (he : ∀ t ∈ Set.uIcc u v, Forced m a b s g ψ t) (h : (∫ t in u..v, g t) ≠ 0) :
    critical a (b+1) s :=
  (profile_test hm ha (by positivity) h s).mp (balance hm (integrated hg hψ he))

/-- There is no oscillatory escape on an interval. If the divided source
fails the threshold, even a continuous switching function has to vanish
at every interior point. The putative trajectory need only be Bochner
integrable and satisfy the scalar equations. -/
theorem switching_zero {m a b s u v : ℝ} {g : ℝ → ℂ} {ψ : ℝ → Space}
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : ¬critical a (b+1) s)
    (hg : ContinuousOn g (Set.Icc u v)) (hψ : IntervalIntegrable ψ volume u v)
    (he : ∀ t ∈ Set.Ioo u v, Forced m a b s g ψ t) {t : ℝ} (ht : t ∈ Set.Ioo u v) :
    g t = 0 := by
  have ho := hg.mono (Set.Ioo_subset_Icc_self (a:=u) (b:=v))
  have h := intervalIntegral.integral_hasDerivAt_right
    (a:=t) (b:=t) (f:=g) (by simp) (ho.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (ho.continuousAt (isOpen_Ioo.mem_nhds ht))
  have e : (fun r => ∫ x in t..r, g x) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hsub : Set.uIcc t r ⊆ Set.Ioo u v := by
      intro x hx
      exact ⟨lt_of_lt_of_le (lt_min ht.1 hr.1) hx.1,lt_of_le_of_lt hx.2 (max_lt ht.2 hr.2)⟩
    have hsub' := hsub.trans Set.Ioo_subset_Icc_self
    have hi : Set.uIcc t r ⊆ Set.uIcc u v := by
      rw [Set.uIcc_of_le (ht.1.trans ht.2).le]
      exact hsub'
    exact by_contra fun hne => hn (integrated_test hm ha hb
      (hg.mono hsub').intervalIntegrable (hψ.mono_set hi) (fun x hx => he x (hsub hx)) hne)
  exact h.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

/-- In the physical case a = 1, there is no additional decay in the
undivided source. No initial condition is needed for the obstruction. -/
theorem no_free_trajectory {m u v : ℝ} (hm : 0 < m) (huv : u < v)
    {c : ℂ} (hc : c ≠ 0) :
    ¬∃ ψ : ℝ → Space, IntervalIntegrable ψ volume u v ∧
      ∀ t ∈ Set.Ioo u v, Forced m 1 0 0 (fun _ => c) ψ t := by
  rintro ⟨ψ,hψ,he⟩
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr huv
  exact hc (switching_zero hm (by norm_num) (by norm_num) (by norm_num [critical])
    continuousOn_const hψ he ht)

#print axioms integrated
#print axioms integrated_test
#print axioms switching_zero
#print axioms no_free_trajectory
end ADM.Quantum.HalfFock.ColouredCubic
