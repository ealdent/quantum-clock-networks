import EinsteinLoopPartial

/-! # Necessity of every term of the seven-term phase series -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {f : ℝ → ℂ}

theorem sum_ge_one (g : Triad) : 1 ≤ (frequencies g).sum := by
  have a : 1 ≤ siteK g.a := TensorForm.K_ge_one (idx g.a 0)
  change 1 ≤ siteK g.a + siteK g.b + siteK g.d
  linarith [siteK_pos g.b,siteK_pos g.d]

/-- The common lower envelope for derivative orders zero through six. -/
theorem required_floor (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) (n : ℕ) (hn : n < 7) :
    ∃ A R : ℝ, 0 < A ∧ ∀ g, R ≤ (frequencies g).sum →
      density c g * A ≤ phaseAt s t c f n g * (frequencies g).sum^7 := by
  have lift {D A x S : ℝ} (hD : 0 ≤ D) (ha' : 0 < A) (hs : 1 ≤ S)
      {j : ℕ} (hj : j ≤ 7) (hx : D*A ≤ x*S^j) :
      D*A ≤ x*S^7 := by
    have hx' := nonneg_of_mul_nonneg_left ((mul_nonneg hD ha'.le).trans hx)
      (pow_pos (zero_lt_one.trans_le hs) j)
    exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hj) hx')
  rcases Nat.even_or_odd n with ⟨j,rfl⟩|⟨j,hj⟩
  · obtain ⟨A,hA,hl⟩ := mass_jet_lower h hc ha j
    refine ⟨A,0,hA,fun g _ => lift (density_nonneg c g) hA (sum_ge_one g)
      (j:=j+j+1) (by omega) ?_⟩
    rw [phaseAt,cost_even h hc]
    exact mul_le_mul_of_nonneg_left (hl g) (density_nonneg _ _)
  · rw [two_mul] at hj
    subst n
    obtain ⟨A,_,R,hA,_,_,hl⟩ := odd_scale j h hr hc ha
    refine ⟨A,R,hA,fun g hg => lift (density_nonneg c g) hA (sum_ge_one g)
      (j:=j+j+1+1+1) (by omega) ?_⟩
    rw [phaseAt,pow_succ,← mul_assoc,cost_odd,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (density_nonneg _ _)
    exact (le_mul_of_one_le_right hA.le (e₁_lower _)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl g hg) (frequencies g).positive.le)

variable (e : Catalog) (u : ℝ)

theorem required_escape (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) (n : ℕ) (hn : n < 7) :
    Tendsto (fun K => ∑ g ∈ cutoff e K, phaseAt s t c f n g.val) atTop atTop := by
  obtain ⟨A,R,hA,hl⟩ := required_floor h hr hc ha n hn
  have hH := Complex.ofReal_ne_zero.mp (rate_ne hc)
  have hpos : ∀ᶠ g : Ordered e in cofinite, 0 ≤ phaseAt s t c f n g.val := by
    filter_upwards [(cofinite_sum e).eventually (eventually_ge_atTop R)] with g hg
    exact nonneg_of_mul_nonneg_left
      ((mul_nonneg (density_nonneg _ _) hA.le).trans (hl g.val hg))
      (pow_pos (frequencies g.val).positive 7)
  have hsum : ¬ Summable (fun g : Ordered e => phaseAt s t c f n g.val) := by
    apply Shell.weight_test e _ (R:=R) (show 0 < hubble c^6 / 10000 * A by positivity)
    intro g _ _ _ hV hg
    have hh := hl (Burst.orient e g).val (by rwa [Shell.orient_sum])
    have hn' := cone_density c (Burst.orient e g).val (by rwa [Shell.orient_sum,orient_V])
    rw [Shell.orient_sum] at hh hn'
    have hs := (frequencies g).positive
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [mul_right_comm,mul_assoc (phaseAt _ _ _ _ _ _),← pow_succ]
    exact (mul_le_mul_of_nonneg_right hn' hA.le).trans hh
  exact (divergent_sums hpos hsum).comp (cutoff_tendsto e)

/-- Every shorter initial subtraction leaves a divergent phase along every
exhaustive net of finite site sets. -/
theorem short_diverges (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) (n : ℕ) (hn : n < 7) :
    Tendsto (residualPhase e s t c u f n) atTop atTop := by
  suffices H : ∀ k m : ℕ, k + m = 6 →
      Tendsto (residualPhase e s t c u f m) atTop atTop from H (6-n) n (by omega)
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [show m = 6 by omega]
    exact six_insufficient e u h hr hc ha
  | succ k ih =>
    intro m hm
    have hv := ih (m+1) (by omega)
    have hz := required_escape e h hr hc ha m (by omega)
    refine tendsto_atTop.mpr fun R => ?_
    filter_upwards [hv.eventually (eventually_ge_atTop R),
      hz.eventually (eventually_ge_atTop 0)] with K hk hk'
    rw [residualPhase_succ]
    exact le_add_of_le_of_nonneg hk hk'

#print axioms required_floor
#print axioms required_escape
#print axioms short_diverges
end ADM.Quantum.HJ.TensorCubic.Loop
