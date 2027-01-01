import SplitGaussianPulseGroup

/-! # Compact uniformity of the microscopic Gaussian law -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}


theorem uniform_of_moving {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : ℕ → X → Y} {g : X → Y} {K : Set X} (hK : IsCompact K) (hc : Continuous g)
    (h : ∀ (p : ℕ → ℕ) (_ : Tendsto p atTop atTop) (x : ℕ → X) (a : X),
      Tendsto x atTop (𝓝 a) → Tendsto (fun j => F (p j) (x j)) atTop (𝓝 (g a))) :
    TendstoUniformlyOn F g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have he (k : ℕ) : ∃ j ≥ k, ∃ x ∈ K, ε ≤ dist (g x) (F j x) := by
    by_contra! hk
    exact hn (eventually_atTop.mpr ⟨k,hk⟩)
  choose p hp x hx he' using he
  obtain ⟨a,_,φ,hφ,hx'⟩ := hK.tendsto_subseq hx
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
  have ht := (hc.tendsto a).comp hx'
  have hd := ht.dist (h _ (hpt.comp hφ.tendsto_atTop) _ a hx')
  rw [dist_self] at hd
  obtain ⟨j,hj⟩ := (hd.eventually_lt_const hε).exists
  exact (not_le.mpr hj) (he' (φ j))

theorem GaussianMoments.subseq (h : GaussianMoments A V) {p : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) : GaussianMoments (fun j => A (p j)) V :=
  fun k u v => (h k u v).comp hp

theorem Generates.subseq (hu : Generates J A e U) (p : ℕ → ℕ) :
    Generates J (fun j => A (p j)) (fun j => e (p j)) (fun j => U (p j)) where
  law j := hu.law (p j)
  core j := hu.core (p j)

/-- The time, bra and ket can all range over a joint compact set. -/
theorem Generates.gaussian_joint (hu : Generates J A e U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) {K : Set (ℝ × H × H)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun j (w : ℝ × H × H) => phase (e j) (w.1/s j) * ⟪w.2.1,U j (w.1/s j) w.2.2⟫_ℂ)
      (fun w => (Real.exp (-V*w.1^2/2):ℂ) * ⟪w.2.1,w.2.2⟫_ℂ) atTop K := by
  refine uniform_of_moving hK (by fun_prop) ?_
  intro p hp X a hX
  exact (hu.subseq p).gaussian_moving hJ (fun j => ha (p j)) (s:=s ∘ p)
    (fun j => hs (p j)) (h.subseq hp) hX.fst_nhds hX.snd_nhds.fst_nhds hX.snd_nhds.snd_nhds

theorem Generates.gaussian_uniform (hu : Generates J A e U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (x y : H) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j t => phase (e j) (t/s j) * ⟪x,U j (t/s j) y⟫_ℂ)
      (fun t => (Real.exp (-V*t^2/2):ℂ) * ⟪x,y⟫_ℂ) atTop K := by
  refine uniform_of_moving hK (by fun_prop) ?_
  intro p hp X a hX
  exact (hu.subseq p).gaussian hJ (fun j => ha (p j)) (s:=s ∘ p)
    (fun j => hs (p j)) (h.subseq hp) hX x y

theorem Generates.gaussian_survival_uniform (hu : Generates J A e U)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) {v : H} (hv : ‖v‖ = 1)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j t => ‖⟪v,U j (t/s j) v⟫_ℂ‖^2)
      (fun t => Real.exp (-V*t^2)) atTop K := by
  refine uniform_of_moving hK (by fun_prop) ?_
  intro p hp X a hX
  exact (hu.subseq p).gaussian_survival hJ (fun j => ha (p j)) (s:=s ∘ p)
    (fun j => hs (p j)) (h.subseq hp) hX hv

#print axioms uniform_of_moving
#print axioms GaussianMoments.subseq
#print axioms Generates.subseq
#print axioms Generates.gaussian_joint
#print axioms Generates.gaussian_uniform
#print axioms Generates.gaussian_survival_uniform
end ADM.SplitWick.Recovery
