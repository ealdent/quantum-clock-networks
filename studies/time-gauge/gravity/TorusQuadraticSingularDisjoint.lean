import TorusQuadraticSingularSignal

/-! Disjointness of local representations at distinct clock readings. The
two clock charts and Hubble parameters are allowed to differ as well. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}


open Pair.Sample (signal signal_anti)
variable {s' c' a' t' : ℝ} {u' : Atlas s' c'}

theorem intertwiner_defect (w : Window u a) (w' : Window u' a') (ht : |t| ≤ a) (ht' : |t'| ≤ a')
    (R : End) (x : ↥neutral) :
    Tendsto (fun n =>
      (R * transport s c {high n} 0 t (probe n) -
       transport s' c' {high n} 0 t' (probe n) * R) x)
      atTop (𝓝 (((signal t:ℂ) - signal t') • R x)) := by
  rw [sub_smul]
  have h := (R.continuous.tendsto _).comp (probe_strong w ht x)
  rw [map_smul] at h
  exact h.sub (probe_strong w' ht' (R x))

theorem probe_disjoint (w : Window u a) (w' : Window u' a') (ht : |t| ≤ a) (ht' : |t'| ≤ a')
    (hne : t ≠ t') {R : End}
    (hR : ∀ᶠ n : ℕ in atTop, R * transport s c {high n} 0 t (probe n) =
      transport s' c' {high n} 0 t' (probe n) * R) : R = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hl := intertwiner_defect w w' ht ht' R x
  have hz : ((signal t:ℂ) - signal t') • R x = 0 := by
    refine tendsto_nhds_unique (hl.congr' ?_) tendsto_const_nhds
    filter_upwards [hR] with n hn
    rw [hn,sub_self,ContinuousLinearMap.zero_apply]
  have hs : (signal t:ℂ) - signal t' ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (signal_anti.injective (Complex.ofReal_injective he)))
  exact (smul_eq_zero.mp hz).resolve_left hs

/-- No bounded nonzero operator intertwines the two representations,
even under a test only on the common local *-algebra. -/
theorem disjoint (w : Window u a) (w' : Window u' a') (ht : |t| ≤ a) (ht' : |t'| ≤ a')
    (hne : t ≠ t') {R : End}
    (hR : ∀ (A : Finset Site) (P : End), Supported A P → Supported A (star P) →
      R * transport s c A 0 t P = transport s' c' A 0 t' P * R) : R = 0 :=
  probe_disjoint w w' ht ht' hne (Eventually.of_forall fun n =>
    hR _ _ (probe_local n).1 (probe_local n).2)

theorem disjoint_initial (w : Window u a) (ht : |t| ≤ a) (hne : t ≠ 0) {R : End}
    (hR : ∀ (A : Finset Site) (P : End), Supported A P → Supported A (star P) →
      R * transport s c A 0 t P = P * R) : R = 0 := by
  refine disjoint w w ht (t':=0) (by simpa using w.pos.le) hne ?_
  intro A P hp hp'
  rw [transport_self]
  exact hR A P hp hp'

/-- A single error budget on all the probes must pay the signal gap
times the norm of the proposed intertwiner. -/
theorem intertwiner_price (w : Window u a) (w' : Window u' a') (ht : |t| ≤ a) (ht' : |t'| ≤ a')
    {R : End} (he : 0 ≤ ε)
    (hR : ∀ᶠ n : ℕ in atTop,
      ‖R * transport s c {high n} 0 t (probe n) -
        transport s' c' {high n} 0 t' (probe n) * R‖ ≤ ε) :
    |signal t - signal t'| * ‖R‖ ≤ ε := by
  by_cases h : signal t - signal t' = 0
  · simpa [h] using he
  have hpos := abs_pos.mpr h
  rw [← le_div_iff₀' hpos]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg he hpos.le) fun x => ?_
  rw [div_mul_eq_mul_div,le_div_iff₀' hpos]
  have hlim := (intertwiner_defect w w' ht ht' R x).norm
  rw [norm_smul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hlim
  apply le_of_tendsto hlim
  filter_upwards [hR] with n hn
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

#print axioms intertwiner_defect
#print axioms probe_disjoint
#print axioms disjoint
#print axioms disjoint_initial
#print axioms intertwiner_price
end ADM.Quantum.Osgood.Quadratic.Singular
